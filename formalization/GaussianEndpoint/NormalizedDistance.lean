import Mathlib.Analysis.Calculus.Deriv.Prod
import GaussianEndpoint.NormalizedEndpoint
import GaussianEndpoint.NormalizedOutputTransfer

/-! The Fisher distance envelope on the full normalized bivariate parameter chart. -/
namespace GaussianEndpoint.NormalizedDistance
open Filter Distance NormalizedWitness Stationarity MeromorphicGerm
open scoped Topology ContDiff Differential
noncomputable section

def fisher (p : Params) := (FisherDistance.distance p.1 p.2.1 p.2.2.1 p.2.2.2).toReal

private theorem along {F : ℝ × ℝ → ℝ} {t T W dw : ℝ} {w : ℝ → ℝ}
    (h : DifferentiableAt ℝ F (t,w t)) (ht : HasDerivAt (fun z => F (z,w t)) T t)
    (hu : HasDerivAt (fun z => F (t,z)) W (w t)) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun z => F (z,w z)) (T+W*dw) t := by
  let D := fderiv ℝ F (t,w t)
  have hD := h.hasFDerivAt
  have h₁ : D (1,0) = T := (hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (w t)))).unique ht
  have h₂ : D (0,1) = W := (hD.comp_hasDerivAt (w t) ((hasDerivAt_const (w t) t).prodMk (hasDerivAt_id (w t)))).unique hu
  apply (hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hw)).congr_deriv
  change D (1,dw) = _
  rw [show ((1,dw) : ℝ × ℝ) = (1,0) + dw • (0,1) by ext <;> simp, map_add, map_smul, h₁,h₂]
  simp [mul_comm]

private theorem partials {t b : ℝ} (ht : 0<t) (hb : 0<b) (u v w : ℝ) :
    let p : Params := (t,b,u,v)
    let j := jet p w
    HasDerivAt (S p) j.Sw w ∧ HasDerivAt (P p) j.Pw w ∧
      HasDerivAt (fun z => S (z,b,u,v) w) j.St t ∧ HasDerivAt (fun z => P (z,b,u,v) w) j.Pt t := by
  let p : Params := (t,b,u,v)
  have hr : 0 < Real.sqrt (t*b) := Real.sqrt_pos.mpr (mul_pos ht hb)
  have hr2 := Real.sq_sqrt (mul_pos ht hb).le
  obtain ⟨sw,pw⟩ := fiber_derivatives p w
  refine ⟨sw,pw,?_,?_⟩
  · have n := (((((hasDerivAt_id t).add_const 1).mul_const (b+1)).add_const ((b+1)*u^2/2)).add
      ((((hasDerivAt_id t).add_const 1).mul_const (v^2)).div_const 2)).add_const (w^2)
    apply (n.div (((hasDerivAt_id t).mul_const b).sqrt (mul_pos ht hb).ne') hr.ne').congr_deriv
    dsimp [jet,reciprocalRoot,S,GaussianEndpoint.spectralSum,spectralSumNumerator]
    field_simp
    grobner
  · have A := (hasDerivAt_const t ((1+u^2/2)^2+(w+u*v/2)^2)).div (hasDerivAt_id t) ht.ne'
    apply ((((((hasDerivAt_id t).add_const b).add_const (u^2)).add_const (v^2)).add A).add_const _).congr_deriv
    dsimp [jet]; ring

private theorem moving {t b u v : ℝ} {w : ℝ → ℝ} (ht : 0<t) (hb : 0<b) (hw : DifferentiableAt ℝ w t) :
    let j := jet (t,b,u,v) (w t)
    HasDerivAt (fun s => S (s,b,u,v) (w s)) (j.St+j.Sw*deriv w t) t ∧
    HasDerivAt (fun s => P (s,b,u,v) (w s)) (j.Pt+j.Pw*deriv w t) t := by
  obtain ⟨sw,pw,st,pt⟩ := partials ht hb u v (w t)
  have hs : DifferentiableAt ℝ (fun p : ℝ×ℝ => S (p.1,b,u,v) p.2) (t,w t) := by
    unfold S GaussianEndpoint.spectralSum spectralSumNumerator; fun_prop (disch := dsimp; positivity)
  have hp : DifferentiableAt ℝ (fun p : ℝ×ℝ => P (p.1,b,u,v) p.2) (t,w t) := by
    unfold P GaussianEndpoint.spectralProduct; fun_prop (disch := dsimp; positivity)
  exact ⟨along hs st sw hw.hasDerivAt,along hp pt pw hw.hasDerivAt⟩

private def logNorm (p : Params) (w : ℝ) := Real.sqrt (E p w/2)

private theorem norm_sq (p : Params) (w : ℝ) : logNorm p w^2 =
    spectralLog (high p w)^2 + spectralLog (low p w)^2 := by
  unfold logNorm E
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- For two distinct regular roots, a nonzero derivative of their sum rules
out the zero denominator of the squared distance envelope. -/
private theorem jet_regular (j : SpectralJet ℝ) {x y : ℝ} (hy : 2 < y) (hxy : y < x)
    (hS : x+y=j.S) (hP : x*y=j.P) (sw : j.Sw ≠ 0) :
    (dx x y j.Sw j.Pw)^2+(dy x y j.Sw j.Pw)^2 ≠ 0 ∧ j.D ≠ 0 := by
  let a := Real.sqrt (x^2-4)
  let b := Real.sqrt (y^2-4)
  let Xw := dx x y j.Sw j.Pw
  let Yw := dy x y j.Sw j.Pw
  have xy := (sub_pos.mpr hxy).ne'
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have ha₂ : a^2=x^2-4 := Real.sq_sqrt (by nlinarith)
  have hb₂ : b^2=y^2-4 := Real.sq_sqrt (by nlinarith)
  have hn : Xw^2+Yw^2 ≠ 0 := by
    intro hz
    obtain ⟨hx,hyy⟩ := sq_add_sq_eq_zero.mp hz
    change (j.Sw*x-j.Pw)/((x-y)*a) = 0 at hx
    change (j.Pw-j.Sw*y)/((x-y)*b) = 0 at hyy
    have n₁ := (div_eq_zero_iff.mp hx).resolve_right (mul_ne_zero xy ha)
    have n₂ := (div_eq_zero_iff.mp hyy).resolve_right (mul_ne_zero xy hb)
    apply mul_ne_zero sw xy
    linear_combination n₁+n₂
  refine ⟨hn,?_⟩
  rw [SpectralJet.D, ← hS, ← hP, ← scaled_norm x y a b j.Sw j.Pw xy ha hb ha₂ hb₂]
  exact mul_ne_zero hn (pow_ne_zero _ (mul_ne_zero (mul_ne_zero xy ha) hb))

theorem pointwise_envelope {t b u v : ℝ} {w : ℝ → ℝ} (hb : 0<b) (hab : b<t)
    (huv : 0<u*v) (hw : DifferentiableAt ℝ w t)
    (hd : DifferentiableAt ℝ (fun s => logNorm (s,b,u,v) (w s)) t)
    (hy : 2 < low (t,b,u,v) (w t)) (hxy : low (t,b,u,v) (w t)<high (t,b,u,v) (w t))
    (hc : deriv (E (t,b,u,v)) (w t)=0) :
    let j := jet (t,b,u,v) (w t)
    j.D ≠ 0 ∧ 8*(deriv (fun s => logNorm (s,b,u,v) (w s)) t)^2 = j.N/j.D := by
  let p : Params := (t,b,u,v)
  let j := jet p (w t)
  let x := high p (w t)
  let y := low p (w t)
  let d (s:ℝ) := logNorm (s,b,u,v) (w s)
  have ht := hb.trans hab
  have sw : j.Sw ≠ 0 := by
    have hpos := (confined (p:=p) hb hab huv hy hxy hc).1
    change 2*(Real.sqrt (t*b))⁻¹*w t ≠ 0
    positivity
  obtain ⟨hS,hP⟩ := roots hxy
  obtain ⟨hn,nz⟩ := jet_regular j hy hxy hS hP sw
  refine ⟨nz,?_⟩
  obtain ⟨ds,dp⟩ := moving (u := u) (v := v) ht hb hw
  obtain ⟨dx',dy'⟩ := log_slopes ds dp hy hxy
  obtain ⟨sw',pw'⟩ := fiber_derivatives p (w t)
  obtain ⟨sx,sy⟩ := log_slopes sw' pw' hy hxy
  let X := fun s => spectralLog (high (s,b,u,v) (w s))
  let Y := fun s => spectralLog (low (s,b,u,v) (w s))
  have totalX : HasDerivAt X (dx x y j.St j.Pt + dx x y j.Sw j.Pw * deriv w t) t := by
    apply dx'.congr_deriv
    change dx x y (j.St+j.Sw*deriv w t) (j.Pt+j.Pw*deriv w t) = _
    unfold dx; ring
  have totalY : HasDerivAt Y (dy x y j.St j.Pt + dy x y j.Sw j.Pw * deriv w t) t := by
    apply dy'.congr_deriv
    change dy x y (j.St+j.Sw*deriv w t) (j.Pt+j.Pw*deriv w t) = _
    unfold dy; ring
  have stat : X t * dx x y j.Sw j.Pw + Y t * dy x y j.Sw j.Pw = 0 := by
    have eq := (twoLogEnergy_hasDerivAt sx sy).deriv.symm.trans hc
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  have hd0 : d t ≠ 0 := by
    intro h
    have eq := norm_sq p (w t)
    change d t^2 = spectralLog x^2+spectralLog y^2 at eq
    rw [h] at eq
    nlinarith [sq_pos_of_pos (spectralLog_pos hy),sq_nonneg (spectralLog x)]
  have env := envelope_squared totalX totalY hd.hasDerivAt (Eventually.of_forall fun s => norm_sq (s,b,u,v) (w s)) stat hd0 hn
  have ha : 0 < x^2-4 := by dsimp [x,p]; nlinarith
  have hb' : 0 < y^2-4 := by dsimp [y,p]; nlinarith
  have D : denominator (x+y) (x*y) j.Sw j.Pw ≠ 0 := by rw [hS,hP]; exact nz
  exact env.trans ((envelope_symmetric x y _ _ j.Sw j.Pw j.St j.Pt (sub_pos.mpr hxy).ne'
    (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hb').ne' (Real.sq_sqrt ha.le) (Real.sq_sqrt hb'.le) D).trans
    (by rw [hS,hP]; rfl))

open GermJet

/-- Membership of the endpoint distance derivative in a coefficient overfield
forces algebraicity of the minimizing skew over that field. -/
theorem derivative_recovers_germ {a b u v : ℝ} {w d : ℝ → ℝ} (ha : 0<a) (hb : 0<b)
    (hw : AnalyticAt ℝ w a) (hd : AnalyticAt ℝ d a)
    (htest : ∀ᶠ t in 𝓝 a, let p : Params := (t,b,u,v)
      (jet p 0).N*(jet p 1).D ≠ (jet p 1).N*(jet p 0).D)
    (henv : ∀ᶠ t in 𝓝 a, let j := jet (t,b,u,v) (w t)
      j.D ≠ 0 ∧ 8*(deriv d t)^2 = j.N/j.D)
    {F : IntermediateField (Coefficients a) (At a)} (dd : (ofReal d hd)′ ∈ F) :
    IsAlgebraic F (ofReal w hw) := by
  let B := Coefficients a
  let i := algebraMap F (At a)
  obtain ⟨t₀,ht₀,rt⟩ := coordinate_mem_coefficients a
  obtain ⟨b₀,hb₀,rb⟩ := RepresentsIn.const B b
  obtain ⟨u₀,hu₀,ru⟩ := RepresentsIn.const B u
  obtain ⟨v₀,hv₀,rv⟩ := RepresentsIn.const B v
  obtain ⟨h₀,hh₀,rh⟩ := NormalizedJet.reciprocal_rep ha hb
  let T := algebraMap B F ⟨t₀,ht₀⟩
  let Z := algebraMap B F ⟨b₀,hb₀⟩
  let U := algebraMap B F ⟨u₀,hu₀⟩
  let V := algebraMap B F ⟨v₀,hv₀⟩
  let H := algebraMap B F ⟨h₀,hh₀⟩
  let W := ofReal w hw
  let D : F := ⟨(ofReal d hd)′,dd⟩
  have t' : Rep (i T) id := rt
  have b' : Rep (i Z) (fun _ => b) := rb
  have u' : Rep (i U) (fun _ => u) := ru
  have v' : Rep (i V) (fun _ => v) := rv
  have h' : Rep (i H) (fun t => (Real.sqrt (t*b))⁻¹) := rh
  have w' : Rep W w := rfl
  have d' : Rep (i D) (deriv d) := by
    change Rep (derivation a (ofReal d hd)) _
    rw [derivation_ofReal]; rfl
  let jf := fun z => NormalizedJet.sliceJet (RingHom.id F) T Z U V H z
  let jh := NormalizedJet.sliceJet (RingHom.id (At a)) (i T) (i Z) (i U) (i V) (i H) W
  let jr (t z : ℝ) := NormalizedJet.realJet (t,b,u,v) z
  let jp := NormalizedJet.sliceJet (Polynomial.C : F →+* Polynomial F) T Z U V H Polynomial.X
  have trial (n : ℕ) : Rep (i (jf n).N) (fun t => (jr t n).N) ∧ Rep (i (jf n).D) (fun t => (jr t n).D) := by
    dsimp only [jf]
    rw [(NormalizedJet.map_ND i T Z U V H (n:F)).1,(NormalizedJet.map_ND i T Z U V H (n:F)).2,map_natCast]
    exact (NormalizedJet.jet_data t' b' u' v' h' (rep_nat n)).1
  have r₀ := trial 0
  have r₁ := trial 1
  simp only [Nat.cast_zero,Nat.cast_one] at r₀ r₁
  have rtrial : Rep (i ((jf 0).N*(jf 1).D-(jf 1).N*(jf 0).D))
      (fun t => (jr t 0).N*(jr t 1).D-(jr t 1).N*(jr t 0).D) := by
    rw [map_sub,map_mul,map_mul]
    exact rep_sub (rep_mul r₀.1 r₁.2) (rep_mul r₁.1 r₀.2)
  have htF := sub_ne_zero.mp ((_root_.map_ne_zero i).mp (rep_ne rtrial (htest.mono fun t h =>
    sub_ne_zero.mpr (by simpa only [jet_eq] using h))))
  obtain ⟨rn,rd⟩ := (NormalizedJet.jet_data t' b' u' v' h' w').1
  have nz : jh.D ≠ 0 := rep_ne rd (henv.mono fun t h => by simpa only [jet_eq,NormalizedJet.realJet,reciprocalRoot,id_eq,Nat.cast_ofNat] using h.1)
  have hv : 8*(i D)^2 = jh.N/jh.D := rep_eq (rep_mul (rep_nat 8) (rep_pow d' 2))
    (rep_div rn rd) (henv.mono fun t h => by simpa only [jet_eq,NormalizedJet.realJet,reciprocalRoot,id_eq,Nat.cast_ofNat] using h.2)
  apply recover_of_rational_envelope jp.N jp.D W (8*D^2)
  · simpa only [jp,(NormalizedJet.eval_ND T Z U V H 0).1,(NormalizedJet.eval_ND T Z U V H 0).2,
      (NormalizedJet.eval_ND T Z U V H 1).1,(NormalizedJet.eval_ND T Z U V H 1).2] using htF
  · rw [(NormalizedJet.aeval_ND T Z U V H W).1,(NormalizedJet.aeval_ND T Z U V H W).2,map_mul,map_pow,map_ofNat]
    exact ((eq_div_iff nz).mp hv).symm

private theorem analytic_norm {g : Params → ℝ} (hg : AnalyticAt ℝ g base) (h0 : g base = 0) :
    ∀ᶠ p : Params in 𝓝 base, AnalyticAt ℝ (fun t => logNorm (t,p.2) (g (t,p.2))) p.1 := by
  obtain ⟨lx,ly⟩ := logs_on_branch hg h0
  filter_upwards [lx.analyticAt.eventually_analyticAt,ly.analyticAt.eventually_analyticAt,regular] with p hx hy hr
  have hpos := spectralLog_pos (hr (g p)).1
  have sl : AnalyticAt ℝ (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have H := (((hx.comp sl).pow 2).add ((hy.comp sl).pow 2)).contDiffAt (n:=ω)
  have A := H.sqrt (by
    change spectralLog (high p (g p))^2+spectralLog (low p (g p))^2 ≠ 0
    positivity)
  apply A.analyticAt.congr
  apply Eventually.of_forall
  intro t
  dsimp [logNorm,E]
  congr 1
  ring

/-- The envelope argument only needs a transcendental minimizing
coordinate and stability of the relative algebraic closure under differentiation. -/
private theorem scalar_conclusion_of {a : ℝ} {w d : ℝ → ℝ} (hw : AnalyticAt ℝ w a)
    (hd : AnalyticAt ℝ d a)
    (F : IntermediateField (RationalParameter a) (At a)) (htr : Transcendental F (ofReal w hw))
    (closed : DifferentiallyClosed (closedStage F))
    (recovers : ∀ F : IntermediateField (Coefficients a) (At a),
      (ofReal d hd)′ ∈ F → IsAlgebraic F (ofReal w hw)) :
    Transcendental F (ofReal d hd) ∧ Transcendental F (ofReal d hd)′ := by
  let V : IntermediateField (Coefficients a) (At a) := closedStage F
  have hn : (ofReal d hd)′ ∉ V := by
    intro h
    have H := recovers V h
    let : Algebra.IsIntegral F (algebraicClosure F (At a)) :=
      ⟨fun z => ((algebraicClosure.isAlgebraic F (At a)).isAlgebraic z).isIntegral⟩
    exact htr ((isIntegral_trans (R := F) _ (show IsIntegral (algebraicClosure F (At a))
      (ofReal w hw) from H.isIntegral)).isAlgebraic)
  exact ⟨fun h => hn (closed _ (mem_algebraicClosure_iff.mpr h)), fun h => hn (mem_algebraicClosure_iff.mpr h)⟩

/-- Transfer any normalized obstruction to distance and its derivative
when the relative algebraic closures are differential fields. -/
theorem distance_of_obstruction (allowed : GermFieldClass) (obs : GermObstruction allowed)
    (closed : ∀ a F, allowed a F → DifferentiallyClosed (closedStage F)) :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∃ hd : AnalyticAt ℝ (fun t => fisher (t,p.2)) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
          Transcendental F (ofReal _ hd) ∧ Transcendental F (ofReal _ hd)′ := by
  obtain ⟨g,hg,h0,hm⟩ := obs
  have near : ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      (∀ w, E p (g p) ≤ E p w) ∧ fisher p = logNorm p (g p) := by
    filter_upwards [second_variance_pos,variance_order,hm,regular] with p b ab h reg huv
    have least := (h huv).1.1
    have eq (k : ℝ) := logEnergy_eq (b.trans ab) b (reg k).1 ((reg k).2.1.trans (reg k).2.2)
    have hr (k : ℝ) : SPDDistance.radius (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 (g p)) ≤
        SPDDistance.radius (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 k) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (least k) (by norm_num))
    refine ⟨fun k => by simpa only [← eq, endpoint] using least k,?_⟩
    rw [fisher,(FisherDistance.minimizing_power (b.trans ab) b hr).1,
      SPDDistance.radius,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),eq]
    rfl
  have regs := near.and (second_variance_pos.and (variance_order.and (regular.and trial_separation)))
  filter_upwards [regs.eventually_nhds,analytic_norm hg h0,hm] with p rn ha h huv
  obtain ⟨hw,htr⟩ := (h huv).2
  let w (t : ℝ) := g (t,p.2)
  let d (t : ℝ) := fisher (t,p.2)
  let q (t : ℝ) := logNorm (t,p.2) (w t)
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have loc := sl.tendsto.eventually rn
  have eq : d =ᶠ[𝓝 p.1] q := loc.mono fun _ H => (H.1 huv).2
  have hd : AnalyticAt ℝ d p.1 := ha.congr eq.symm
  have env : ∀ᶠ t in 𝓝 p.1, let j := jet (t,p.2) (w t)
      j.D ≠ 0 ∧ 8*(deriv d t)^2=j.N/j.D := by
    filter_upwards [loc,hw.eventually_analyticAt,ha.eventually_analyticAt,eq.eventually_nhds] with t J aw aq eq'
    obtain ⟨nh,b,ab,reg,_⟩ := J
    obtain ⟨h1,h2,h3⟩ := reg (w t)
    have min : IsLocalMin (E (t,p.2)) (w t) := Eventually.of_forall (nh huv).1
    have eqt : d =ᶠ[𝓝 t] q := eq'
    rw [eqt.deriv_eq]
    exact pointwise_envelope (t := t) b ab huv aw.differentiableAt aq.differentiableAt h1 (h2.trans h3) min.deriv_eq_zero
  have J := rn.self_of_nhds
  exact ⟨hd, fun F hF ↦ scalar_conclusion_of hw hd F (htr F hF) (closed _ F hF) (fun _ dd =>
    derivative_recovers_germ (J.2.1.trans J.2.2.1) J.2.1 hw hd
      (loc.mono fun t H => H.2.2.2.2 huv) env dd)⟩

/-- The distance defined as the infimum of Fisher lengths, and its derivative in
the first variance coordinate, lie outside every finite mixed tower on the
open set of nearby endpoints with positive product of mean coordinates. -/
theorem inverse_fisher_distance_obstruction :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∃ hd : AnalyticAt ℝ (fun t => fisher (t,p.2)) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
          Transcendental F (ofReal _ hd) ∧ Transcendental F (ofReal _ hd)′ :=
  distance_of_obstruction (fun _ F ↦ RankOneInverseTower F) mixed_endpoint_obstruction
    (fun a F t ↦ by
      let V : IntermediateField (Coefficients a) (At a) := closedStage F
      have hV : RankOneInverseTower V := t.closedStage
      exact hV.closed)

/-- There is a nonempty open set in the four independent normalized coordinates
on which the scalar distance and its derivative are both excluded. -/
theorem open_distance_of (allowed : GermFieldClass)
    (obs : ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∃ hd : AnalyticAt ℝ (fun t => fisher (t,p.2)) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
          Transcendental F (ofReal _ hd) ∧ Transcendental F (ofReal _ hd)′) :
    ∃ U : Set Params, IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, 0 < p.2.1 ∧ p.2.1 < p.1 ∧ positiveMeans p ∧
      ∃ hd : AnalyticAt ℝ (fun t => fisher (t,p.2)) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
          Transcendental F (ofReal _ hd) ∧ Transcendental F (ofReal _ hd)′ := by
  obtain ⟨V,inc,ho,hb⟩ := mem_nhds_iff.mp (second_variance_pos.and (variance_order.and obs))
  obtain ⟨op,ne⟩ := positive_region ho hb
  refine ⟨V ∩ {p | positiveMeans p},op,ne,?_⟩
  intro p ⟨v,uv⟩
  exact ⟨(inc v).1,(inc v).2.1,uv,(inc v).2.2 uv⟩

theorem open_fisher_distance_obstruction :
    ∃ U : Set Params, IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, 0 < p.2.1 ∧ p.2.1 < p.1 ∧ positiveMeans p ∧
      ∃ hd : AnalyticAt ℝ (fun t => fisher (t,p.2)) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
          Transcendental F (ofReal _ hd) ∧ Transcendental F (ofReal _ hd)′ :=
  open_distance_of (fun _ F ↦ RankOneInverseTower F) inverse_fisher_distance_obstruction

end
end GaussianEndpoint.NormalizedDistance
