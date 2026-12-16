import GaussianEndpoint.SpectralCalculus
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Joint spectral regularity and minimization when the two covariance eigenvalues
and both mean entries of the normalized bivariate Gaussian vary independently. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter Stationarity
open scoped Topology ContDiff
noncomputable section

abbrev Params := ℝ × ℝ × ℝ × ℝ
abbrev Inputs := Params × ℝ
abbrev base : Params := (8,2,0,0)

def S (p : Params) := GaussianEndpoint.spectralSum p.1 p.2.1 p.2.2.1 p.2.2.2
def P (p : Params) := GaussianEndpoint.spectralProduct p.1 p.2.1 p.2.2.1 p.2.2.2
def high (p : Params) (w : ℝ) := (S p w + Real.sqrt (S p w^2-4*P p w))/2
def low (p : Params) (w : ℝ) := (S p w - Real.sqrt (S p w^2-4*P p w))/2
def E (p : Params) (w : ℝ) := 2*(spectralLog (high p w)^2+spectralLog (low p w)^2)

def linearCoeff (p : Params) := (1/p.1-1/p.2.1)*(p.2.2.1*p.2.2.2)
def quadCoeff (p : Params) := 1/p.1+1/p.2.1
def reciprocalRoot (p : Params) := (Real.sqrt (p.1*p.2.1))⁻¹

theorem sum_poly (p : Params) (w : ℝ) : S p w = S p 0+reciprocalRoot p*w^2 := by
  exact spectralSum_quadratic _ _ _ _ w

theorem product_poly (p : Params) (w : ℝ) :
    P p w = P p 0+linearCoeff p*w+quadCoeff p*w^2 := by
  simpa only [P, linearCoeff, quadCoeff, one_div, mul_comm (p.2.2.1 * p.2.2.2)] using
    spectralProduct_quadratic p.1 p.2.1 p.2.2.1 p.2.2.2 w

def positiveMeans (p : Params) := 0 < p.2.2.1*p.2.2.2

theorem second_variance_pos : ∀ᶠ p : Params in 𝓝 base, 0 < p.2.1 :=
  continuousAt_const.eventually_lt (by fun_prop) (by norm_num)

theorem variance_order : ∀ᶠ p : Params in 𝓝 base, p.2.1 < p.1 :=
  ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num)

/-- Fix the second eigenvalue at two and vary both means together. -/
def standardSlice (p : ℝ × ℝ) : Params := (p.1, 2, p.2, p.2)

theorem standardSlice_analytic : AnalyticAt ℝ standardSlice (8, 0) := by
  unfold standardSlice
  apply ContDiffAt.analyticAt
  fun_prop

theorem standardSlice_positive (p : ℝ × ℝ) (he : p.2 ≠ 0) : positiveMeans (standardSlice p) :=
  mul_self_pos.mpr he

theorem on_standardSlice {P : Params → Prop} (h : ∀ᶠ p in 𝓝 base, positiveMeans p → P p) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 → P (standardSlice p) := by
  filter_upwards [standardSlice_analytic.continuousAt.tendsto.eventually h] with p hp he
  exact hp (standardSlice_positive p he)

theorem standardSlice_high (p : ℝ × ℝ) (w : ℝ) :
    high (standardSlice p) w = highRoot p.1 p.2 w := by
  simp only [standardSlice, high, highRoot, S, P, witness_sum, witness_product]

theorem standardSlice_low (p : ℝ × ℝ) (w : ℝ) :
    low (standardSlice p) w = lowRoot p.1 p.2 w := by
  simp only [standardSlice, low, lowRoot, S, P, witness_sum, witness_product]

theorem standardSlice_energy (p : ℝ × ℝ) : E (standardSlice p) = energy p.1 p.2 := by
  funext w
  simp only [E, energy, standardSlice_high, standardSlice_low]

theorem roots {p : Params} {w : ℝ} (sep : low p w < high p w) :
    high p w + low p w = S p w ∧ high p w * low p w = P p w := by
  unfold high low at *
  have pos : 0 < Real.sqrt (S p w ^ 2 - 4 * P p w) := by linarith
  constructor
  · ring
  · nlinarith [Real.sq_sqrt (Real.sqrt_pos.mp pos).le]

private def testA (q : ℝ) (p : Params) := quadCoeff p-q*reciprocalRoot p
private def testC (q : ℝ) (p : Params) := q^2-q*S p 0+P p 0

private theorem spectral_test (q : ℝ) (p : Params) (w : ℝ) :
    q^2-q*S p w+P p w = testA q p*w^2+linearCoeff p*w+testC q p := by
  rw [sum_poly p w,product_poly p w]; unfold testA testC; ring

private lemma h16 : Real.sqrt 16 = 4 := by
  rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num)]

set_option maxHeartbeats 1000000 in
private theorem test_continuous (q : ℝ) :
    ContinuousAt (testA q) base ∧ ContinuousAt linearCoeff base ∧ ContinuousAt (testC q) base := by
  unfold testA testC S P GaussianEndpoint.spectralSum spectralSumNumerator GaussianEndpoint.spectralProduct
    reciprocalRoot quadCoeff linearCoeff
  constructor
  · fun_prop (disch := norm_num [h16])
  · constructor <;> fun_prop (disch := norm_num [h16])

private theorem quadratic_pos {a b c : ℝ} (ha : 0 < a) (hd : b^2 < 4*a*c) (w : ℝ) :
    0 < a*w^2+b*w+c := by
  apply pos_of_mul_pos_right (a := 4*a) _ (by positivity)
  nlinarith [sq_nonneg (2*a*w+b)]

/-- A single four-dimensional neighborhood separates both spectral roots from
the collision thresholds simultaneously on the whole unbounded skew fiber. -/
theorem regular : ∀ᶠ p : Params in 𝓝 base, ∀ w, 2 < low p w ∧ low p w < 3 ∧ 3 < high p w := by
  have basevals : 0 < testA 2 base ∧ testA 3 base < 0 ∧
      linearCoeff base^2 < 4*testA 2 base*testC 2 base ∧
      linearCoeff base^2 < 4*testA 3 base*testC 3 base := by
    norm_num [testA,testC,linearCoeff,quadCoeff,reciprocalRoot,S,P,GaussianEndpoint.spectralSum,
      spectralSumNumerator,GaussianEndpoint.spectralProduct,h16]
  obtain ⟨a,b,c,d⟩ := basevals
  obtain ⟨A,B,C⟩ := test_continuous 2
  obtain ⟨A',_,C'⟩ := test_continuous 3
  filter_upwards [continuousAt_const.eventually_lt A a,A'.eventually_lt continuousAt_const b,
    (B.pow 2).eventually_lt ((continuousAt_const.mul A).mul C) c,
    (B.pow 2).eventually_lt ((continuousAt_const.mul A').mul C') d] with p hA hA' h₂ h₃ w
  let s := S p w
  let m := P p w
  let D := Real.sqrt (s^2-4*m)
  have v2 : 0 < 2^2-2*s+m := by rw [spectral_test]; exact quadratic_pos hA h₂ w
  have v3 : 3^2-3*s+m < 0 := by
    rw [spectral_test]
    have hh := quadratic_pos (a := -testA 3 p) (b := -linearCoeff p) (c := -testC 3 p)
      (by linarith) (by dsimp at h₃; nlinarith) w
    linarith
  have hd : 0 < s^2-4*m := by nlinarith [sq_nonneg (s-6)]
  have hh : D^2 = s^2-4*m := Real.sq_sqrt hd.le
  have HP : 0 < D := Real.sqrt_pos.mpr hd
  have hL : (s-D)/2 < 3 := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ s-6-D by linarith) (show 0 ≤ s-6+D by linarith)]
  have hH : 3 < (s+D)/2 := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ 6-s-D by linarith) (show 0 ≤ 6-s+D by linarith)]
  refine ⟨?_,hL,hH⟩
  change 2 < (s-D)/2
  by_contra! bad
  nlinarith [mul_nonneg (show 0 ≤ 4-s+D by linarith) (show 0 ≤ s+D-4 by linarith)]

theorem centered_energy : E base = energy 8 0 := standardSlice_energy (8, 0)

private theorem logs_analytic :
    ContDiffAt ℝ ω (fun z : Inputs => spectralLog (high z.1 z.2)) (base,0) ∧
    ContDiffAt ℝ ω (fun z : Inputs => spectralLog (low z.1 z.2)) (base,0) := by
  have hs : ContDiffAt ℝ ω (fun z : Inputs => S z.1 z.2) (base,0) := by
    unfold S GaussianEndpoint.spectralSum spectralSumNumerator; fun_prop (disch := norm_num [h16])
  have hp : ContDiffAt ℝ ω (fun z : Inputs => P z.1 z.2) (base,0) := by
    unfold P GaussianEndpoint.spectralProduct; fun_prop (disch := norm_num)
  have hD : S base 0 ^ 2 - 4*P base 0 ≠ 0 := by
    norm_num [S,P,GaussianEndpoint.spectralSum,spectralSumNumerator,GaussianEndpoint.spectralProduct,h16]
  have hroot := ((hs.pow 2).sub (contDiffAt_const.mul hp)).sqrt hD
  have hx : ContDiffAt ℝ ω (fun z : Inputs => high z.1 z.2) (base,0) := (hs.add hroot).div_const 2
  have hy : ContDiffAt ℝ ω (fun z : Inputs => low z.1 z.2) (base,0) := (hs.sub hroot).div_const 2
  have hlog {r : ℝ} (hr : 2 < r) : ContDiffAt ℝ ω spectralLog r := by
    have hr' : r^2-4 ≠ 0 := by nlinarith
    have ha : spectralArgument r ≠ 0 := by unfold spectralArgument; positivity
    exact ((contDiffAt_id.add (((contDiffAt_id.pow 2).sub contDiffAt_const).sqrt hr')).div_const 2).log ha
  obtain ⟨l,m,h⟩ := regular.self_of_nhds 0
  exact ⟨(hlog (l.trans (m.trans h))).comp (f := fun z : Inputs => high z.1 z.2) (base,0) hx,(hlog l).comp (f := fun z : Inputs => low z.1 z.2) (base,0) hy⟩

private theorem partial_analytic {f : Inputs → ℝ} (hf : ContDiffAt ℝ ω f (base,0)) :
    ContDiffAt ℝ ω (fun z : Inputs => deriv (fun w => f (z.1,w)) z.2) (base,0) := by
  have hc : ContDiffAt ℝ ω (fun p : Inputs × ℝ => f (p.1.1,p.2)) ((base,0),0) :=
    hf.comp (f := fun p : Inputs × ℝ => (p.1.1,p.2)) _ (by fun_prop)
  have hd : ContDiffAt ℝ ω (fun z : Inputs => fderiv ℝ (fun w => f (z.1,w)) z.2) (base,0) :=
    hc.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  exact hd.clm_apply contDiffAt_const

private theorem invertible {A : ℝ →L[ℝ] ℝ} (ha : A 1 ≠ 0) : A.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext_ring
    change A ((A 1)⁻¹ • (1 : ℝ)) = 1
    rw [map_smul]; simp [ha]
  · apply ContinuousLinearMap.ext_ring; simp [ha]

private def gradient (z : Inputs) := deriv (E z.1) z.2

/-- The four-dimensional endpoint family has a jointly analytic critical branch
through the centered model, with positive Hessian and local uniqueness. -/
theorem analytic_critical_branch :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
      (∀ᶠ p in 𝓝 base, deriv (E p) (g p) = 0) ∧
      (∀ᶠ z : Inputs in 𝓝 (base,0),
        (deriv (E z.1) z.2 = 0 ↔ g z.1 = z.2) ∧ 0 < deriv (deriv (E z.1)) z.2) := by
  obtain ⟨x,y⟩ := logs_analytic
  have hE : ContDiffAt ℝ ω (fun z : Inputs => E z.1 z.2) (base,0) :=
    contDiffAt_const.mul ((x.pow 2).add (y.pow 2))
  have hg : ContDiffAt ℝ ω gradient (base,0) := partial_analytic hE
  have hh := partial_analytic hg
  have hpath : HasFDerivAt (fun w : ℝ => (base,w) : ℝ → Inputs) (ContinuousLinearMap.inr ℝ Params ℝ) 0 := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) base (0:ℝ)).prodMk (hasFDerivAt_id 0) using 1
  have hder := ((hg.differentiableAt (by simp)).hasFDerivAt.comp 0 hpath).hasDerivAt.deriv
  have hinv : (fderiv ℝ gradient (base,0) ∘L ContinuousLinearMap.inr ℝ Params ℝ).IsInvertible := by
    apply invertible
    rw [← hder]
    change deriv (deriv (E base)) 0 ≠ 0
    rw [centered_energy]
    exact base_hessian_pos.ne'
  have hz : gradient (base,0) = 0 := by
    unfold gradient; rw [centered_energy]
    exact base_critical
  refine ⟨hg.implicitFunction (by simp) hinv,(hg.contDiffAt_implicitFunction (by simp) hinv).analyticAt,
    hg.implicitFunction_apply_self _ _,?_,?_⟩
  · exact (hg.eventually_apply_implicitFunction (by simp) hinv).mono (fun _ eq => eq.trans hz)
  · filter_upwards [hg.eventually_apply_eq_iff_implicitFunction (by simp) hinv,
      continuousAt_const.eventually_lt hh.continuousAt (by change 0 < deriv (deriv (E base)) 0; rw [centered_energy]; exact base_hessian_pos)]
      with z eq pos
    rw [hz] at eq
    exact ⟨eq,pos⟩

def logSlope (x : ℝ) := spectralLog x/Real.sqrt (x^2-4)

theorem fiber_derivatives (p : Params) (w : ℝ) :
    HasDerivAt (S p) (2 * reciprocalRoot p * w) w ∧
    HasDerivAt (P p) (linearCoeff p + 2 * quadCoeff p * w) w := by
  constructor
  · rw [funext (sum_poly p)]
    apply ((((hasDerivAt_id w).pow 2).const_mul (reciprocalRoot p)).const_add _).congr_deriv
    dsimp; ring
  · rw [funext (product_poly p)]
    apply ((((hasDerivAt_id w).const_mul (linearCoeff p)).const_add _).add
      (((hasDerivAt_id w).pow 2).const_mul (quadCoeff p))).congr_deriv
    dsimp; ring

theorem energy_deriv {p : Params} {w : ℝ} (hy : 2 < low p w) (hxy : low p w < high p w) :
    let x := high p w
    let y := low p w
    let s := 2*reciprocalRoot p*w
    let d := linearCoeff p + 2*quadCoeff p*w
    HasDerivAt (E p) (4/(x-y)*((x*logSlope x-y*logSlope y)*s+(logSlope y-logSlope x)*d)) w := by
  obtain ⟨ds, dp⟩ := fiber_derivatives p w
  obtain ⟨hx, hy⟩ := log_slopes ds dp hy hxy
  apply (twoLogEnergy_hasDerivAt hx hy).congr_deriv
  change 4 * (spectralLog (high p w) * dx (high p w) (low p w) _ _ +
      spectralLog (low p w) * dy (high p w) (low p w) _ _) = _
  simp only [dx, dy, logSlope, div_eq_mul_inv, mul_inv_rev]
  ring

def confinementEnd (p : Params) := -(linearCoeff p)/(2*quadCoeff p)

/-- Every regular critical point on a positive-mean-product slice is inside
a single explicit finite interval; its width vanishes at the centered model. -/
theorem confined {p : Params} {w : ℝ} (hb : 0 < p.2.1) (ha : p.2.1 < p.1)
    (huv : positiveMeans p) (hy : 2 < low p w) (hxy : low p w < high p w)
    (hc : deriv (E p) w=0) : 0 < w ∧ w < confinementEnd p := by
  let x := high p w
  let y := low p w
  let A := x*logSlope x-y*logSlope y
  let B := logSlope y-logSlope x
  obtain ⟨ord₁,ord₂⟩ := spectral_slopes_ordered hy hxy
  have a : 0 < A := sub_pos.mpr ord₂
  have b : 0 < B := sub_pos.mpr ord₁
  have hq : 0 < quadCoeff p := by unfold quadCoeff; have := hb.trans ha; positivity
  have hs : 0 < reciprocalRoot p := by unfold reciprocalRoot; have := hb.trans ha; positivity
  have hl : linearCoeff p < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr (one_div_lt_one_div_of_lt hb ha)) huv
  have eq := (energy_deriv hy hxy).deriv.symm.trans hc
  have zero : A*(2*reciprocalRoot p*w) + B*(linearCoeff p+2*quadCoeff p*w)=0 :=
    (mul_eq_zero.mp eq).resolve_left (div_ne_zero (by norm_num) (sub_ne_zero.mpr hxy.ne'))
  constructor
  · by_contra! neg
    have hS := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*reciprocalRoot p by positivity) neg
    have hP := add_neg_of_neg_of_nonpos hl (mul_nonpos_of_nonneg_of_nonpos (show 0≤2*quadCoeff p by positivity) neg)
    linarith [mul_nonpos_of_nonneg_of_nonpos a.le hS,mul_neg_of_pos_of_neg b hP]
  · apply (lt_div_iff₀ (show 0<2*quadCoeff p by positivity)).mpr
    by_contra! ge
    have wp : 0 < w := pos_of_mul_pos_left (lt_of_lt_of_le (neg_pos.mpr hl) ge) (by positivity)
    have hS : 0 < 2*reciprocalRoot p*w := by positivity
    have hP : 0 ≤ linearCoeff p+2*quadCoeff p*w := by linarith [show w*(2*quadCoeff p)=2*quadCoeff p*w by ring]
    linarith [mul_pos a hS,mul_nonneg b.le hP]

private theorem coercive {p : Params} (ha : 0 < p.1) (hb : 0 < p.2.1) :
    Tendsto (E p) (cocompact ℝ) atTop := by
  have sq : Tendsto (fun w : ℝ => w^2) (cocompact ℝ) atTop := by
    simpa only [Function.comp_def,Real.norm_eq_abs,sq_abs] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  have ss : Tendsto (S p) (cocompact ℝ) atTop :=
    (tendsto_atTop_add_const_left _ _ sq).atTop_div_const (Real.sqrt_pos.mpr (mul_pos ha hb))
  have x : Tendsto (high p) (cocompact ℝ) atTop := by
    apply tendsto_atTop_mono _ (ss.atTop_div_const (by norm_num : (0:ℝ)<2))
    intro w; unfold high; linarith [Real.sqrt_nonneg (S p w ^ 2 - 4*P p w)]
  have harg : Tendsto (fun w => spectralArgument (high p w)) (cocompact ℝ) atTop := by
    apply tendsto_atTop_mono _ (x.atTop_div_const (by norm_num : (0:ℝ)<2))
    intro w; unfold spectralArgument; linarith [Real.sqrt_nonneg (high p w^2-4)]
  have hl : Tendsto (fun w => spectralLog (high p w)) (cocompact ℝ) atTop := Real.tendsto_log_atTop.comp harg
  apply tendsto_atTop_mono _ ((tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp hl)
  intro w
  change spectralLog (high p w)^2 ≤ 2*(spectralLog (high p w)^2+spectralLog (low p w)^2)
  nlinarith [sq_nonneg (spectralLog (high p w)),sq_nonneg (spectralLog (low p w))]

/-- Each sufficiently nearby normalized model with positive product of its
two mean coordinates has precisely one critical point and one global
minimizer on the whole real skew fiber. -/
theorem analytic_minimizer :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base=0 ∧
      ∀ᶠ p in 𝓝 base, positiveMeans p →
        (∀ w, deriv (E p) w=0 ↔ w=g p) ∧ (∀ w, E p (g p) ≤ E p w) ∧
        (∀ w, E p w=E p (g p) ↔ w=g p) ∧ 0 < deriv (deriv (E p)) (g p) := by
  obtain ⟨g,hg,g0,hcrit,hlocal⟩ := analytic_critical_branch
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hlocal
  obtain ⟨l,r,⟨hl,hr⟩,box⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have C : ContinuousAt confinementEnd base := by unfold confinementEnd linearCoeff quadCoeff; fun_prop (disch := norm_num)
  have rpos : confinementEnd base < r := by simpa [confinementEnd,linearCoeff] using hr
  refine ⟨g,hg,g0,?_⟩
  filter_upwards [hU,hcrit,regular,C.eventually_lt continuousAt_const rpos,second_variance_pos,variance_order]
    with p hp cg reg hc b ab huv
  have chart {w : ℝ} (crit : deriv (E p) w=0) :
      (deriv (E p) w=0 ↔ g p=w) ∧ 0 < deriv (deriv (E p)) w := by
    obtain ⟨y,ym,mx⟩ := reg w
    obtain ⟨hp',hc'⟩ := confined b ab huv y (ym.trans mx) crit
    exact hUV (a := (p,w)) ⟨hp,box ⟨hl.trans hp',hc'.trans hc⟩⟩
  have uniq (w : ℝ) : deriv (E p) w=0 ↔ w=g p :=
    ⟨fun h => ((chart h).1.mp h).symm,fun h => h ▸ cg⟩
  have cont : Continuous (E p) := continuous_iff_continuousAt.mpr fun w =>
    (energy_deriv (reg w).1 ((reg w).2.1.trans (reg w).2.2)).continuousAt
  obtain ⟨m,hm⟩ := cont.exists_forall_le (coercive (b.trans ab) b)
  have isg {w : ℝ} (h : ∀ z, E p w ≤ E p z) := (uniq w).1 (IsLocalMin.deriv_eq_zero (Eventually.of_forall h))
  have least : ∀ w, E p (g p) ≤ E p w := isg hm ▸ hm
  exact ⟨uniq,least,fun w => ⟨fun h => isg (fun v => h ▸ least v),congrArg (E p)⟩,(chart cg).2⟩

def ratio (g : Params → ℝ) (p : Params) :=
  spectralLog (high p (g p)) / spectralLog (low p (g p))

theorem logs_on_branch {g : Params → ℝ} (hg : AnalyticAt ℝ g base) (h0 : g base=0) :
    ContDiffAt ℝ ω (fun p => spectralLog (high p (g p))) base ∧
    ContDiffAt ℝ ω (fun p => spectralLog (low p (g p))) base := by
  have sl : ContDiffAt ℝ ω (fun p : Params => (p,g p)) base := contDiffAt_id.prodMk hg.contDiffAt
  obtain ⟨x,y⟩ := logs_analytic
  rw [← h0] at x y
  exact ⟨x.comp (f := fun p : Params => (p,g p)) base sl,
    y.comp (f := fun p : Params => (p,g p)) base sl⟩

def algebraicRatio (p : Params) (w : ℝ) :=
  let x := high p w
  let y := low p w
  let s := 2*reciprocalRoot p*w
  let d := linearCoeff p+2*quadCoeff p*w
  ((s*y-d)*Real.sqrt (x^2-4))/((s*x-d)*Real.sqrt (y^2-4))

/-- On the confined critical branch the two spectral logarithms satisfy an
explicit algebraic ratio, with a strictly positive denominator. -/
theorem critical_ratio {p : Params} {w : ℝ} (hb : 0 < p.2.1) (ha : p.2.1 < p.1)
    (huv : positiveMeans p) (hy : 2 < low p w) (hxy : low p w < high p w)
    (hc : deriv (E p) w=0) : spectralLog (high p w) = algebraicRatio p w * spectralLog (low p w) := by
  let x := high p w
  let y := low p w
  let s := 2*reciprocalRoot p*w
  let d := linearCoeff p+2*quadCoeff p*w
  have ⟨hw,hc'⟩ := confined hb ha huv hy hxy hc
  have hq : 0 < quadCoeff p := by unfold quadCoeff; have := hb.trans ha; positivity
  have hs : 0 < s := by dsimp [s,reciprocalRoot]; have := hb.trans ha; positivity
  have wp := (lt_div_iff₀ (show 0<2*quadCoeff p by positivity)).mp hc'
  have hd : d < 0 := by dsimp [d]; linarith [show w*(2*quadCoeff p)=2*quadCoeff p*w by ring]
  have nx : 0 < s*x-d := by have : 0 < x := (by dsimp [x]; linarith); linarith [mul_pos hs this]
  have ax : Real.sqrt (x^2-4) ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [x]; nlinarith)).ne'
  have ay : Real.sqrt (y^2-4) ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [y]; nlinarith)).ne'
  have eq := (energy_deriv hy hxy).deriv.symm.trans hc
  have zero := (mul_eq_zero.mp eq).resolve_left (div_ne_zero (by norm_num) (sub_ne_zero.mpr hxy.ne'))
  change (x*logSlope x-y*logSlope y)*s+(logSlope y-logSlope x)*d=0 at zero
  change spectralLog x = ((s*y-d)*Real.sqrt (x^2-4))/((s*x-d)*Real.sqrt (y^2-4))*spectralLog y
  unfold logSlope at zero
  field_simp [ax,ay] at zero
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero nx.ne' ay)).mpr
  linear_combination zero

theorem standardSlice_ratio (g : Params → ℝ) (p : ℝ × ℝ) :
    ratio g (standardSlice p) = branchRatio (g ∘ standardSlice) p := by
  simp only [ratio, branchRatio, standardSlice_high, standardSlice_low, Function.comp_apply]

/-- The total derivative in the first covariance eigenvalue stays nonzero under
independent perturbations of the other eigenvalue and of both mean entries. -/
theorem varying_ratio {g : Params → ℝ} (hg : AnalyticAt ℝ g base) (h0 : g base=0) :
    ∀ᶠ p in 𝓝 base, deriv (fun t => ratio g (t,p.2)) p.1 ≠ 0 := by
  obtain ⟨x,y⟩ := logs_on_branch hg h0
  have H : ContDiffAt ℝ ω (ratio g) base := x.div y (spectralLog_pos (regular.self_of_nhds _).1).ne'
  have comp : ContDiffAt ℝ ω (fun z : Params × ℝ => ratio g (z.2,z.1.2)) (base,8) :=
    H.comp (f := fun z : Params × ℝ => (z.2,z.1.2)) (base,8) (by fun_prop)
  have diff : ContDiffAt ℝ ω (fun z : Params => fderiv ℝ (fun t => ratio g (t,z.2)) z.1) base :=
    comp.fderiv (g := Prod.fst) contDiffAt_fst (by simp)
  have con : ContinuousAt (fun z : Params => deriv (fun t => ratio g (t,z.2)) z.1) base :=
    (diff.clm_apply (contDiffAt_const (c := (1:ℝ)))).continuousAt
  apply con.eventually_ne
  have D := branchRatio_base_derivative (hg.comp (f := standardSlice) standardSlice_analytic) h0
  have eq : (fun t : ℝ => ratio g (t, base.2)) = fun t => branchRatio (g ∘ standardSlice) (t, 0) :=
    funext fun t => standardSlice_ratio g (t, 0)
  rw [eq,D.deriv]
  exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne'))

end
end GaussianEndpoint.NormalizedWitness
