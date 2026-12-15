import Mathlib.Analysis.Calculus.Deriv.Prod
import GaussianEndpoint.Distance
import GaussianEndpoint.FisherDistance
import GaussianEndpoint.InverseEndpoint
import GaussianEndpoint.GermJet

/-! The scalar distance of the moving bivariate witness and its rational differential envelope. -/
namespace GaussianEndpoint.EndpointDistance
open Filter Distance Stationarity
open scoped Topology ContDiff
noncomputable section

def jet (t e w : ℝ) := sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ w

def value (w : ℝ → ℝ) (e t : ℝ) := Real.sqrt (energy t e (w t)/2)

theorem along {F : ℝ × ℝ → ℝ} {t T W dw : ℝ} {w : ℝ → ℝ}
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

private theorem moving_invariants {w : ℝ → ℝ} {t dw e : ℝ} (ht : 0 < t) (hw : HasDerivAt w dw t) :
    let j := jet t e (w t)
    HasDerivAt (fun z => Stationarity.spectralSum z e (w z)) (j.St+j.Sw*dw) t ∧
    HasDerivAt (fun z => Stationarity.spectralProduct z e (w z)) (j.Pt+j.Pw*dw) t := by
  obtain ⟨sw,pw,st,pt⟩ := actual_derivatives ht e (w t)
  change HasDerivAt (fun z => GaussianEndpoint.spectralSum t 2 e e z) _ _ at sw
  change HasDerivAt (fun z => GaussianEndpoint.spectralProduct t 2 e e z) _ _ at pw
  simp_rw [witness_sum, witness_product] at sw pw st pt
  have hs : DifferentiableAt ℝ (fun p : ℝ×ℝ => Stationarity.spectralSum p.1 e p.2) (t, w t) := by
    unfold Stationarity.spectralSum
    fun_prop (disch := dsimp; positivity)
  have hp : DifferentiableAt ℝ (fun p : ℝ×ℝ => Stationarity.spectralProduct p.1 e p.2) (t, w t) := by
    unfold Stationarity.spectralProduct
    fun_prop (disch := dsimp; positivity)
  exact ⟨along hs st sw hw, along hp pt pw hw⟩

def plusRoot (S P : ℝ → ℝ) (z : ℝ) := (S z + Real.sqrt (S z ^ 2 - 4*P z))/2
def minusRoot (S P : ℝ → ℝ) (z : ℝ) := (S z - Real.sqrt (S z ^ 2 - 4*P z))/2
def dx (x y s p : ℝ) := (s*x-p)/((x-y)*Real.sqrt (x^2-4))
def dy (x y s p : ℝ) := (p-s*y)/((x-y)*Real.sqrt (y^2-4))

theorem log_slopes {S P : ℝ → ℝ} {t s p : ℝ}
    (hs : HasDerivAt S s t) (hp : HasDerivAt P p t)
    (hy : 2 < minusRoot S P t) (hxy : minusRoot S P t < plusRoot S P t) :
    let x := plusRoot S P t
    let y := minusRoot S P t
    HasDerivAt (fun z => spectralLog (plusRoot S P z)) (dx x y s p) t ∧
    HasDerivAt (fun z => spectralLog (minusRoot S P z)) (dy x y s p) t := by
  let r := Real.sqrt (S t ^ 2 - 4*P t)
  have gap : plusRoot S P t - minusRoot S P t = r := by unfold plusRoot minusRoot r; ring
  have hr : 0 < r := gap ▸ sub_pos.mpr hxy
  have hrad := ((hs.pow 2).sub (hp.const_mul 4)).sqrt (Real.sqrt_pos.mp hr).ne'
  have hi := (spectralLog_hasDerivAt (hy.trans hxy)).comp t ((hs.add hrad).div_const 2)
  have lo := (spectralLog_hasDerivAt hy).comp t ((hs.sub hrad).div_const 2)
  dsimp only
  constructor
  · apply hi.congr_deriv
    unfold dx
    rw [gap]
    change 1 / Real.sqrt (plusRoot S P t ^ 2 - 4) * ((s+(2*S t^1*s-4*p)/(2*r))/2) =
      (s*plusRoot S P t - p)/(r*Real.sqrt (plusRoot S P t ^ 2 - 4))
    have ha : Real.sqrt (plusRoot S P t ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
    field_simp
    unfold plusRoot r
    ring
  · apply lo.congr_deriv
    unfold dy
    rw [gap]
    change 1 / Real.sqrt (minusRoot S P t ^ 2 - 4) * ((s-(2*S t^1*s-4*p)/(2*r))/2) =
      (p-s*minusRoot S P t)/(r*Real.sqrt (minusRoot S P t ^ 2 - 4))
    have ha : Real.sqrt (minusRoot S P t ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
    field_simp
    unfold minusRoot r
    ring

private theorem sq_value (w : ℝ → ℝ) (e t : ℝ) : value w e t ^ 2 =
    spectralLog (highRoot t e (w t)) ^2 + spectralLog (lowRoot t e (w t)) ^2 := by
  unfold value energy
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.sq_sqrt (by positivity)

/-- For two distinct regular roots, a nonzero derivative of their sum rules
out the zero denominator of the squared distance envelope. -/
theorem jet_regular (j : SpectralJet ℝ) {x y : ℝ} (hy : 2 < y) (hxy : y < x)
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
    have hx : Xw = 0 := by nlinarith [sq_nonneg Xw, sq_nonneg Yw, sq_nonneg (Xw+1), sq_nonneg (Xw-1)]
    have hyy : Yw = 0 := by nlinarith [sq_nonneg Xw, sq_nonneg Yw, sq_nonneg (Yw+1), sq_nonneg (Yw-1)]
    change (j.Sw*x-j.Pw)/((x-y)*a) = 0 at hx
    change (j.Pw-j.Sw*y)/((x-y)*b) = 0 at hyy
    have n₁ := (div_eq_zero_iff.mp hx).resolve_right (mul_ne_zero xy ha)
    have n₂ := (div_eq_zero_iff.mp hyy).resolve_right (mul_ne_zero xy hb)
    apply mul_ne_zero sw xy
    linear_combination n₁+n₂
  have hD : j.D ≠ 0 := by
    have hnorm : (Xw^2+Yw^2)*((x-y)*a*b)^2 = j.D := by
      calc
        _ = (j.Sw*x-j.Pw)^2*b^2+(j.Pw-j.Sw*y)^2*a^2 := by
          change (((j.Sw*x-j.Pw)/((x-y)*a))^2+((j.Pw-j.Sw*y)/((x-y)*b))^2)*_ = _
          field_simp
        _ = _ := by rw [ha₂, hb₂]; unfold SpectralJet.D; rw [← hS, ← hP]; unfold denominator; ring
    rw [← hnorm]
    exact mul_ne_zero hn (pow_ne_zero _ (mul_ne_zero (mul_ne_zero xy ha) hb))
  exact ⟨hn,hD⟩

/-- The polynomial envelope holds at every differentiable regular minimizing branch. -/
theorem pointwise_envelope {w : ℝ → ℝ} {t e : ℝ} (ht : 2 < t) (he : e ≠ 0)
    (hw : DifferentiableAt ℝ w t) (hd : DifferentiableAt ℝ (value w e) t)
    (hy : 2 < lowRoot t e (w t)) (hxy : lowRoot t e (w t) < highRoot t e (w t))
    (hc : deriv (energy t e) (w t) = 0) :
    let j := jet t e (w t)
    j.D ≠ 0 ∧ 8*(deriv (value w e) t)^2 = j.N/j.D := by
  let j := jet t e (w t)
  let x := highRoot t e (w t)
  let y := lowRoot t e (w t)
  let a := Real.sqrt (x^2-4)
  let b := Real.sqrt (y^2-4)
  let dw := deriv w t
  have ht' : 0 < t := by linarith
  have xy : x-y ≠ 0 := (sub_pos.mpr hxy).ne'
  have xa : 0 ≤ x^2-4 := by dsimp [x]; nlinarith
  have yb : 0 ≤ y^2-4 := by dsimp [y]; nlinarith
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [x]; nlinarith)).ne'
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [y]; nlinarith)).ne'
  have ha₂ : a^2 = x^2-4 := Real.sq_sqrt xa
  have hb₂ : b^2 = y^2-4 := Real.sq_sqrt yb
  have hSW : j.Sw = sumSlope t (w t) := by simp [j, jet, sliceJet, sumSlope, div_eq_mul_inv]
  have hPW : j.Pw = productSlope t e (w t) := by simp [j, jet, sliceJet, productSlope]
  have sw : j.Sw ≠ 0 := by
    rw [hSW]
    exact (div_pos (mul_pos (by norm_num) (critical_point_confined ht he hy hxy hc).1)
      (Real.sqrt_pos.mpr (by positivity))).ne'
  have hs₁ := (actual_invariants t e (w t)).1.trans (witness_sum ..)
  have hp₁ := (actual_invariants t e (w t)).2.trans (witness_product ..)
  obtain ⟨hxS,hxP⟩ := SpectralEnergy.witness_roots hxy
  have hS : x+y = j.S := hxS.trans hs₁.symm
  have hP : x*y = j.P := hxP.trans hp₁.symm
  let Xw := dx x y j.Sw j.Pw
  let Yw := dy x y j.Sw j.Pw
  let Xt := dx x y j.St j.Pt
  let Yt := dy x y j.St j.Pt
  obtain ⟨hn,hD⟩ := jet_regular j hy hxy hS hP sw
  refine ⟨hD, ?_⟩
  obtain ⟨ds,dp⟩ := moving_invariants (e := e) ht' hw.hasDerivAt
  obtain ⟨hx,hy'⟩ := log_slopes ds dp hy hxy
  have totalX : HasDerivAt (fun z => spectralLog (highRoot z e (w z))) (Xt+Xw*dw) t := by
    apply hx.congr_deriv
    change dx x y (j.St+j.Sw*dw) (j.Pt+j.Pw*dw) = _
    dsimp [dx,Xt,Xw]; ring
  have totalY : HasDerivAt (fun z => spectralLog (lowRoot z e (w z))) (Yt+Yw*dw) t := by
    apply hy'.congr_deriv
    change dy x y (j.St+j.Sw*dw) (j.Pt+j.Pw*dw) = _
    dsimp [dy,Yt,Yw]; ring
  have sw' := spectralSum_deriv t e (w t)
  have pw' := spectralProduct_deriv t e (w t)
  rw [← hSW] at sw'
  rw [← hPW] at pw'
  obtain ⟨fx,fy⟩ := log_slopes sw' pw' hy hxy
  have stat : spectralLog x*Xw+spectralLog y*Yw = 0 := by
    have hf := (((fx.pow 2).add (fy.pow 2)).const_mul 2).deriv.symm.trans hc
    change 2*(2*(spectralLog x)^1*Xw+2*(spectralLog y)^1*Yw) = 0 at hf
    linarith
  have hdist : value w e t ≠ 0 := by
    intro hz
    have H := sq_value w e t
    rw [hz] at H
    change (0:ℝ)^2 = spectralLog x^2+spectralLog y^2 at H
    nlinarith [sq_pos_of_pos (spectralLog_pos hy), sq_nonneg (spectralLog x)]
  have env := envelope_squared totalX totalY hd.hasDerivAt (Eventually.of_forall (sq_value w e)) stat hdist hn
  have hD' : denominator (x+y) (x*y) j.Sw j.Pw ≠ 0 := by rw [hS,hP]; exact hD
  exact env.trans ((envelope_symmetric x y a b j.Sw j.Pw j.St j.Pt xy ha hb ha₂ hb₂ hD').trans
    (by rw [hS,hP]; rfl))

open MeromorphicGerm
open scoped Differential Matrix.Norms.Frobenius

def fisherValue (e t : ℝ) := (FisherDistance.distance t 2 e e).toReal

private theorem analytic_value {g : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ g (8,0)) (h0 : g (8,0) = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), AnalyticAt ℝ (value (fun t => g (t,p.2)) p.2) p.1 := by
  obtain ⟨lx,ly⟩ := logs_on_branch_contDiff hg h0
  filter_upwards [lx.analyticAt.eventually_analyticAt, ly.analyticAt.eventually_analyticAt,
    eventually_regular] with p hx hy hreg
  obtain ⟨hy2,_,_⟩ := hreg (g p)
  have hpos := spectralLog_pos hy2
  have sl : AnalyticAt ℝ (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have H := (((hx.comp sl).pow 2).add ((hy.comp sl).pow 2)).contDiffAt (n := ω)
  have A := H.sqrt (by
    change spectralLog (highRoot p.1 p.2 (g p))^2 + spectralLog (lowRoot p.1 p.2 (g p))^2 ≠ 0
    positivity)
  apply A.analyticAt.congr
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply, Pi.add_apply, Pi.pow_apply, value, energy, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- All ingredients for the differential-field argument in one real endpoint slice.
The value and derivative here are those of the Fisher path-length infimum. -/
theorem regular_distance_germs :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
    ∃ (w : ℝ → ℝ) (hw : AnalyticAt ℝ w p.1) (_hd : AnalyticAt ℝ (fisherValue p.2) p.1),
      (∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
        Transcendental F (ofReal w hw)) ∧
      (∀ᶠ t in 𝓝 p.1, let j := jet t p.2 (w t)
       j.D ≠ 0 ∧ 8*(deriv (fisherValue p.2) t)^2 = j.N/j.D) := by
  obtain ⟨g,hg,h0,hen⟩ := inverse_endpoint_obstruction
  have nearT : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 2 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      (∀ w, energy p.1 p.2 (g p) ≤ energy p.1 p.2 w) ∧
      fisherValue p.2 p.1 = value (fun t => g (t,p.2)) p.2 p.1 := by
    filter_upwards [nearT,hen,SpectralEnergy.eventually_witness_energy] with p ht H hE he
    have hF (w : ℝ) : ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2/2 = energy p.1 p.2 w :=
      (SpectralEnergy.logEnergy_eq_frobenius _).symm.trans (hE w)
    have hm (w : ℝ) := (H he).1.1 w
    simp only [hF] at hm
    have h := FisherDistance.witness_distance_sq (by linarith : 0 < p.1) hE hm
    exact ⟨hm, (Real.sqrt_sq ENNReal.toReal_nonneg).symm.trans (congrArg Real.sqrt h)⟩
  filter_upwards [near.eventually_nhds, nearT.eventually_nhds, eventually_regular.eventually_nhds,
    analytic_value hg h0, hen] with p hnear ht hreg hv H he
  obtain ⟨hw,htr⟩ := (H he).2
  let w := fun t => g (t,p.2)
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have I := sl.tendsto.eventually hnear
  have Veq : fisherValue p.2 =ᶠ[𝓝 p.1] value w p.2 := I.mono fun _ h => (h he).2
  refine ⟨w,hw,hv.congr Veq.symm,htr,?_⟩
  filter_upwards [I, sl.tendsto.eventually ht, sl.tendsto.eventually hreg,
    hw.eventually_analyticAt,hv.eventually_analyticAt,Veq.eventually_nhds] with t hn hT hr hw' hd' heq
  obtain ⟨h1,h2,h3⟩ := hr (w t)
  have hm : IsLocalMin (energy t p.2) (w t) := Eventually.of_forall (hn he).1
  have HD : fisherValue p.2 =ᶠ[𝓝 t] value w p.2 := heq
  rw [HD.deriv_eq]
  exact pointwise_envelope hT he hw'.differentiableAt hd'.differentiableAt h1 (h2.trans h3) hm.deriv_eq_zero

/-- The envelope argument only needs a transcendental minimizing
coordinate and stability of the relative algebraic closure under differentiation. -/
theorem scalar_conclusion_of {a : ℝ} {w d : ℝ → ℝ} (hw : AnalyticAt ℝ w a)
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

theorem closed_relative_tower {a : ℝ} (F : IntermediateField (RationalParameter a) (At a))
    (t : RankOneInverseTower F) : DifferentiallyClosed (closedStage F) := by
  let V : IntermediateField (Coefficients a) (At a) := closedStage F
  have hV : RankOneInverseTower V := t.closedStage
  exact hV.closed

theorem scalar_tower_conclusion {a : ℝ} {w d : ℝ → ℝ} (hw : AnalyticAt ℝ w a)
    (hd : AnalyticAt ℝ d a)
    (htr : ∀ F : IntermediateField (RationalParameter a) (At a), RankOneInverseTower F →
      Transcendental F (ofReal w hw))
    (recovers : ∀ F : IntermediateField (Coefficients a) (At a),
      (ofReal d hd)′ ∈ F → IsAlgebraic F (ofReal w hw))
    (F : IntermediateField (RationalParameter a) (At a)) (tower : RankOneInverseTower F) :
    Transcendental F (ofReal d hd) ∧ Transcendental F (ofReal d hd)′ :=
  scalar_conclusion_of hw hd F (htr F tower) (closed_relative_tower F tower) recovers

/-- The Fisher distance and its endpoint derivative on every nearby nonzero-mean
slice are transcendental over every finite mixed tower of rank-one differential
extensions and inverse primitives of exponentials of constant-coefficient
polynomials. The distance is the Gaussian path-length infimum. -/
theorem inverse_fisher_distance_obstruction :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∃ hd : AnalyticAt ℝ (fisherValue p.2) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
          Transcendental F (ofReal (fisherValue p.2) hd) ∧
          Transcendental F (ofReal (fisherValue p.2) hd)′ := by
  have pos : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [regular_distance_germs,nearby_polynomial_separation,pos] with p R sep hp he
  obtain ⟨w,hw,hd,htr,henv⟩ := R he
  exact ⟨hd, scalar_tower_conclusion hw hd htr (fun _ dd =>
    GermJet.distance_derivative_recovers_germ hp hw hd (sep he) henv dd)⟩

/-- In particular, the distance and its derivative are missed by every finite
tower of differential steps of ordinary transcendence degree at most one. -/
theorem rank_one_fisher_distance_obstruction :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∃ hd : AnalyticAt ℝ (fisherValue p.2) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
          Transcendental F (ofReal (fisherValue p.2) hd) ∧
          Transcendental F (ofReal (fisherValue p.2) hd)′ := by
  filter_upwards [inverse_fisher_distance_obstruction] with p h he
  obtain ⟨hd,ht⟩ := h he
  exact ⟨hd,fun F tower => ht F tower.withInverse⟩

end
end GaussianEndpoint.EndpointDistance
