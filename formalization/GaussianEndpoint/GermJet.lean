import GaussianEndpoint.RatioRecovery
import GaussianEndpoint.WitnessCurve

/-! Lift the derivative envelope and its nonconstancy test from pointwise
Gaussian data to an arbitrary intermediate field of endpoint germs. -/
namespace GaussianEndpoint.GermJet
open Filter MeromorphicGerm Distance
open scoped Topology Differential
noncomputable section

def Rep {a : ℝ} (v : At a) (f : ℝ → ℝ) :=
  v.val = Germ.ofFun (fun t => (f t : ℂ))

variable {a : ℝ} {x y : At a} {f g : ℝ → ℝ}

theorem rep_add (hx : Rep x f) (hy : Rep y g) : Rep (x+y) (fun t => f t+g t) := by
  change x.val + y.val = _
  rw [hx,hy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_add _ _).symm)

theorem rep_sub (hx : Rep x f) (hy : Rep y g) : Rep (x-y) (fun t => f t-g t) := by
  change x.val - y.val = _
  rw [hx,hy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_sub _ _).symm)

theorem rep_mul (hx : Rep x f) (hy : Rep y g) : Rep (x*y) (fun t => f t*g t) := by
  change x.val * y.val = _
  rw [hx,hy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_mul _ _).symm)

theorem rep_pow (hx : Rep x f) (n : ℕ) : Rep (x^n) (fun t => f t^n) := by
  change x.val ^ n = _
  rw [hx]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_pow _ _).symm)

theorem rep_nat (n : ℕ) : Rep (a := a) (n : At a) (fun _ => (n : ℝ)) := by
  have h : (algebraMap ℂ (At a)) (n : ℂ) = (n : At a) := map_natCast _ _
  rw [← h]
  change Germ.ofFun (fun _ => (n : ℂ)) = _
  simp [Rep]

theorem rep_inv (hx : Rep x f) : Rep x⁻¹ (fun t => (f t)⁻¹) := by
  let z := fun t => (f t : ℂ)
  have hmer : MeromorphicAt z a := by
    obtain ⟨h,hm,he⟩ := x.property
    exact hm.congr (Germ.coe_eq.mp (he.trans hx))
  have hi : of a z⁻¹ hmer.inv = x⁻¹ := by
    rcases hmer.eventually_eq_zero_or_eventually_ne_zero with hz | hn
    · have xz : x = 0 := Subtype.ext (hx.trans (Germ.coe_eq.mpr hz))
      rw [xz, inv_zero]
      exact Subtype.ext (Germ.coe_eq.mpr (hz.mono fun _ h => by simp [h]))
    · apply eq_inv_of_mul_eq_one_left
      apply Subtype.ext
      change Germ.ofFun z⁻¹ * x.val = _
      rw [hx]
      exact Germ.coe_eq.mpr (hn.mono fun _ h => inv_mul_cancel₀ h)
  rw [← hi]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_inv _).symm)

theorem rep_div (hx : Rep x f) (hy : Rep y g) : Rep (x/y) (fun t => f t/g t) := by
  simpa [div_eq_mul_inv] using rep_mul hx (rep_inv hy)

theorem rep_eq (hx : Rep x f) (hy : Rep y g) (h : f =ᶠ[𝓝 a] g) : x=y :=
  Subtype.ext (hx.trans ((Germ.coe_eq.mpr ((h.filter_mono nhdsWithin_le_nhds).mono
    (fun _ ht => congrArg Complex.ofReal ht))).trans hy.symm))

theorem rep_ne (hx : Rep x f) (h : ∀ᶠ t in 𝓝 a, f t ≠ 0) : x ≠ 0 := by
  intro h₀
  have he : (fun t => (f t : ℂ)) =ᶠ[𝓝[≠] a] 0 := Germ.coe_eq.mp (hx.symm.trans (congrArg Subtype.val h₀))
  obtain ⟨_, ht, ht'⟩ := (he.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ht' (Complex.ofReal_eq_zero.mp ht)

private theorem jet_data {T U H W : At a} {t e h w : ℝ → ℝ} (t' : Rep T t)
    (e' : Rep U e) (h' : Rep H h) (w' : Rep W w) :
    let p := sliceJet (RingHom.id (At a)) T U H W
    let j := fun b => sliceJet (RingHom.id ℝ) (t b) (e b) (h b) (w b)
    (Rep p.N (fun b => (j b).N) ∧ Rep p.D (fun b => (j b).D)) ∧
    (Rep (RatioRecovery.total p) (fun b => RatioRecovery.total (j b)) ∧
      Rep (RatioRecovery.product p) (fun b => RatioRecovery.product (j b))) := by
  have c1 := rep_nat (a := a) 1
  have c2 := rep_nat (a := a) 2
  have c3 := rep_nat (a := a) 3
  have c4 := rep_nat (a := a) 4
  have c8 := rep_nat (a := a) 8
  have e₂ := rep_pow e' 2
  have half := rep_div e₂ c2
  have b := rep_pow (rep_add c1 half) 2
  have A := rep_add b (rep_pow (rep_add w' half) 2)
  have B := rep_add b (rep_pow (rep_sub w' half) 2)
  have S := rep_mul (rep_add (rep_add (rep_add (rep_mul (rep_add t' c1) c3)
    (rep_div (rep_mul c3 e₂) c2)) (rep_div (rep_mul (rep_add t' c1) e₂) c2))
    (rep_pow w' 2)) h'
  have P := rep_add (rep_add (rep_add (rep_add t' c2) (rep_mul c2 e₂))
    (rep_mul A (rep_inv t'))) (rep_mul B (rep_div c1 c2))
  have Sw := rep_mul (rep_mul c2 w') h'
  have Pw := rep_add (rep_mul (rep_sub (rep_div c1 t') (rep_div c1 c2)) e₂)
    (rep_mul (rep_mul c2 (rep_add (rep_div c1 t') (rep_div c1 c2))) w')
  have St := rep_sub (rep_mul (rep_add c3 half) h') (rep_mul S (rep_div c1 (rep_mul c2 t')))
  have Pt := rep_sub c1 (rep_mul A (rep_inv (rep_pow t' 2)))
  have N := rep_mul c8 (rep_pow (rep_sub (rep_mul Sw Pt) (rep_mul Pw St)) 2)
  have D := rep_add (rep_sub (rep_mul (rep_pow Sw 2)
    (rep_add (rep_sub (rep_mul c2 (rep_pow P 2)) (rep_mul c4 (rep_pow S 2))) (rep_mul c8 P)))
    (rep_mul (rep_mul (rep_mul (rep_mul c2 Sw) Pw) S) (rep_sub P c4)))
    (rep_mul (rep_pow Pw 2) (rep_sub (rep_sub (rep_pow S 2) (rep_mul c2 P)) c8))

  refine ⟨⟨N,D⟩, rep_pow D 2, ?_⟩
  exact rep_mul (rep_pow (rep_add (rep_sub (rep_mul (rep_pow Sw 2) P) (rep_mul (rep_mul Sw Pw) S))
    (rep_pow Pw 2)) 2) (rep_sub (rep_pow (rep_add P c4) 2) (rep_mul c4 (rep_pow S 2)))

private theorem jet_map {F K : Type*} [Field F] [Field K] (i : F →+* K) (t e h w : F) :
    let j := sliceJet (RingHom.id F) t e h w
    let q := sliceJet (RingHom.id K) (i t) (i e) (i h) (i w)
    i j.N = q.N ∧ i j.D = q.D := by
  constructor <;> simp only [SpectralJet.N, SpectralJet.D, numerator, denominator, sliceJet,
    RingHom.id_apply, map_add, map_sub, map_mul, map_pow, map_div₀, map_inv₀, map_one, map_ofNat]

private def trial (e b : ℝ) : ℝ :=
  let h := (Real.sqrt (2*b))⁻¹
  let l := sliceJet (RingHom.id ℝ) b e h 0
  let r := sliceJet (RingHom.id ℝ) b e h 1
  l.N*r.D-r.N*l.D

set_option maxHeartbeats 2200000 in
private theorem trial_cont {a e : ℝ} (ha : 0 < a) : ContinuousAt (trial e) a := by
  unfold trial SpectralJet.N SpectralJet.D sliceJet numerator denominator
  dsimp
  fun_prop (disch := positivity)

/-- The pointwise distance envelope, together with its two finite trial
fibers, forces the minimizing skew germ to be algebraic whenever the
distance derivative belongs to the output field. -/
theorem distance_derivative_recovers_germ {a e : ℝ} {w d : ℝ → ℝ} (ha : 0 < a)
    (hw : AnalyticAt ℝ w a) (hd : AnalyticAt ℝ d a)
    (htest : let j := sliceJet (Polynomial.C : ℝ →+* Polynomial ℝ) a e (Real.sqrt (2*a))⁻¹ Polynomial.X
             j.N.eval 0 * j.D.eval 1 ≠ j.N.eval 1 * j.D.eval 0)
    (henv : ∀ᶠ t in 𝓝 a, let j := sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ (w t)
      j.D ≠ 0 ∧ 8 * (deriv d t)^2 = j.N / j.D)
    {F : IntermediateField (Coefficients a) (At a)} (dd : (ofReal d hd)′ ∈ F) :
    IsAlgebraic F (ofReal w hw) := by
  let B := Coefficients a
  let i := algebraMap F (At a)
  obtain ⟨t₀,ht₀,rt⟩ := coordinate_mem_coefficients a
  obtain ⟨e₀,he₀,re⟩ := RepresentsIn.const B e
  obtain ⟨h₀,hh₀,rh⟩ := (sqrt_coordinate_mem_coefficients ha).inv
  let T := algebraMap B F ⟨t₀,ht₀⟩
  let U := algebraMap B F ⟨e₀,he₀⟩
  let H := algebraMap B F ⟨h₀,hh₀⟩
  let W := ofReal w hw
  let D : F := ⟨(ofReal d hd)′,dd⟩
  have t' : Rep (i T) (fun t : ℝ => t) := rt
  have e' : Rep (i U) (fun _ => e) := re
  have h' : Rep (i H) (fun t => (Real.sqrt (2*t))⁻¹) := rh
  have w' : Rep W w := rfl
  have d' : Rep (i D) (deriv d) := by
    change Rep (derivation a (ofReal d hd)) _
    rw [derivation_ofReal]
    rfl
  let jf := fun z => sliceJet (RingHom.id F) T U H z
  let jh := sliceJet (RingHom.id (At a)) (i T) (i U) (i H) W
  let jr := fun t z => sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ z
  have eval_at (n : ℕ) :
      Rep (i (jf (n:F)).N) (fun t => (jr t n).N) ∧ Rep (i (jf (n:F)).D) (fun t => (jr t n).D) := by
    obtain ⟨hn,hd⟩ := jet_map i T U H (n:F)
    dsimp only [jf, jr]
    rw [hn, hd, map_natCast]
    exact (jet_data t' e' h' (rep_nat n)).1
  have r₀ := eval_at 0
  have r₁ := eval_at 1
  simp only [Nat.cast_zero, Nat.cast_one] at r₀ r₁
  have htr : trial e a ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa only [(eval_ND a e (Real.sqrt (2*a))⁻¹ 0).1,
      (eval_ND a e (Real.sqrt (2*a))⁻¹ 0).2, (eval_ND a e (Real.sqrt (2*a))⁻¹ 1).1,
      (eval_ND a e (Real.sqrt (2*a))⁻¹ 1).2] using htest
  have rtrial : Rep (i ((jf 0).N*(jf 1).D - (jf 1).N*(jf 0).D)) (trial e) := by
    rw [map_sub, map_mul, map_mul]
    exact rep_sub (rep_mul r₀.1 r₁.2) (rep_mul r₁.1 r₀.2)
  have htF : (jf 0).N*(jf 1).D ≠ (jf 1).N*(jf 0).D := by
    apply sub_ne_zero.mp
    exact (_root_.map_ne_zero i).mp (rep_ne rtrial ((trial_cont ha).eventually_ne htr))
  obtain ⟨rn,rd⟩ := (jet_data t' e' h' w').1
  have nz : jh.D ≠ 0 := rep_ne rd (henv.mono fun t h => h.1)
  have hv : 8*(i D)^2 = jh.N/jh.D := rep_eq (rep_mul (rep_nat 8) (rep_pow d' 2))
    (rep_div rn rd) (henv.mono fun _ h => h.2)
  have same : sliceJet i T U H W = jh := by
    simp only [jh, sliceJet, RingHom.id_apply, map_sub, map_add, map_div₀, map_mul, map_inv₀,
      map_pow, map_one, map_ofNat]
  apply distance_derivative_recovers_skew T U H D W _ (same ▸ nz) (same ▸ hv)
  simpa only [(eval_ND T U H 0).1, (eval_ND T U H 0).2, (eval_ND T U H 1).1,
    (eval_ND T U H 1).2] using htF

open RatioRecovery

private def ratioTrial (e b : ℝ) : ℝ :=
  let h := (Real.sqrt (2*b))⁻¹
  let l := sliceJet (RingHom.id ℝ) b e h 0
  let r := sliceJet (RingHom.id ℝ) b e h 1
  total l*product r-total r*product l

private theorem ratio_map {F K : Type*} [Field F] [Field K] (i : F →+* K) (t e h w : F) :
    let j := sliceJet (RingHom.id F) t e h w
    let q := sliceJet (RingHom.id K) (i t) (i e) (i h) (i w)
    i (total j) = total q ∧ i (product j) = product q := by
  constructor <;> simp only [total, product, SpectralJet.D, sliceJet, denominator, RingHom.id_apply,
    map_add, map_mul, map_sub, map_pow, map_div₀, map_inv₀, map_one, map_ofNat]

private theorem ratio_aeval {F K : Type*} [Field F] [Field K] [Algebra F K] (t e h : F) (w : K) :
    let j := sliceJet (Polynomial.C : F →+* Polynomial F) t e h Polynomial.X
    let q := sliceJet (RingHom.id K) (algebraMap F K t) (algebraMap F K e) (algebraMap F K h) w
    Polynomial.aeval w (total j) = total q ∧ Polynomial.aeval w (product j) = product q := by
  constructor <;> simp only [total, product, SpectralJet.D, denominator, sliceJet, RingHom.id_apply,
    map_pow, map_mul, map_add, map_sub, map_ofNat, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
    map_div₀, map_inv₀]

/-- The stationary ratio determines the skew algebraically as a germ.
The trial test uses different values of the formal skew at the same endpoint,
so it works over any output field containing the ratio. -/
theorem ratio_recovers_germ {a e : ℝ} {w r : ℝ → ℝ} (ha : 0 < a)
    (hw : AnalyticAt ℝ w a) (hr : AnalyticAt ℝ r a)
    (htest : ∀ᶠ b in 𝓝 a,
      let j := sliceJet (Polynomial.C : ℝ →+* Polynomial ℝ) b e (Real.sqrt (2*b))⁻¹ Polynomial.X
      (total j).eval 0 * (product j).eval 1 ≠ (total j).eval 1 * (product j).eval 0)
    (henv : ∀ᶠ t in 𝓝 a, let j := sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ (w t)
      total j = (r t + (r t)⁻¹)^2 * product j)
    {F : IntermediateField (Coefficients a) (At a)} (rr : ofReal r hr ∈ F) :
    IsAlgebraic F (ofReal w hw) := by
  let B := Coefficients a
  let i := algebraMap F (At a)
  obtain ⟨t₀,ht₀,rt⟩ := coordinate_mem_coefficients a
  obtain ⟨e₀,he₀,re⟩ := RepresentsIn.const B e
  obtain ⟨h₀,hh₀,rh⟩ := (sqrt_coordinate_mem_coefficients ha).inv
  let T := algebraMap B F ⟨t₀,ht₀⟩
  let U := algebraMap B F ⟨e₀,he₀⟩
  let H := algebraMap B F ⟨h₀,hh₀⟩
  let W := ofReal w hw
  let R : F := ⟨ofReal r hr,rr⟩
  have t' : Rep (i T) id := rt
  have e' : Rep (i U) (fun _ => e) := re
  have h' : Rep (i H) (fun t => (Real.sqrt (2*t))⁻¹) := rh
  have w' : Rep W w := rfl
  have r' : Rep (i R) r := rfl
  let jf := fun z => sliceJet (RingHom.id F) T U H z
  let jr := fun t z => sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ z
  let jh := sliceJet (RingHom.id (At a)) (i T) (i U) (i H) W
  let jp := sliceJet (Polynomial.C : F →+* Polynomial F) T U H Polynomial.X
  have eval_at (n : ℕ) :
      Rep (i (total (jf n))) (fun t => total (jr t n)) ∧
      Rep (i (product (jf n))) (fun t => product (jr t n)) := by
    obtain ⟨hn,hd⟩ := ratio_map i T U H (n:F)
    dsimp only [jf,jr]
    rw [hn,hd,map_natCast]
    exact (jet_data t' e' h' (rep_nat n)).2
  have r₀ := eval_at 0
  have r₁ := eval_at 1
  simp only [Nat.cast_zero, Nat.cast_one] at r₀ r₁
  have htr : ∀ᶠ b in 𝓝 a, ratioTrial e b ≠ 0 := by
    filter_upwards [htest] with b hb
    apply sub_ne_zero.mpr
    simpa only [(eval_pair b e (Real.sqrt (2*b))⁻¹ 0).1,
      (eval_pair b e (Real.sqrt (2*b))⁻¹ 0).2, (eval_pair b e (Real.sqrt (2*b))⁻¹ 1).1,
      (eval_pair b e (Real.sqrt (2*b))⁻¹ 1).2] using hb
  have rtrial : Rep (i (total (jf 0)*product (jf 1) - total (jf 1)*product (jf 0)))
      (ratioTrial e) := by
    rw [map_sub, map_mul, map_mul]
    exact rep_sub (rep_mul r₀.1 r₁.2) (rep_mul r₁.1 r₀.2)
  have htF := sub_ne_zero.mp ((_root_.map_ne_zero i).mp (rep_ne rtrial htr))
  obtain ⟨rtot,rprod⟩ := (jet_data t' e' h' w').2
  have hv : total jh = (i R + (i R)⁻¹)^2 * product jh := rep_eq rtot
    (rep_mul (rep_pow (rep_add r' (rep_inv r')) 2) rprod) henv
  apply recover_of_rational_envelope (total jp) (product jp) W ((R+R⁻¹)^2)
  · simpa only [jp, (eval_pair T U H 0).1, (eval_pair T U H 0).2, (eval_pair T U H 1).1,
      (eval_pair T U H 1).2] using htF
  · rw [(ratio_aeval T U H W).1, (ratio_aeval T U H W).2, map_pow, map_add, map_inv₀]
    exact hv

end
end GaussianEndpoint.GermJet
