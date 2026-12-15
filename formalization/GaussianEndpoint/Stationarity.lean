import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real spectral energy on the paper's witness slice with covariance diag(t, 2)
and mean (e, e). The fiber coordinate is w. -/
namespace GaussianEndpoint
namespace Stationarity

noncomputable section
open Filter
open scoped Topology

def spectralSum (t e w : ℝ) : ℝ :=
  ((t + 1) * 3 + 3 * e ^ 2 / 2 + (t + 1) * e ^ 2 / 2 + w ^ 2) / Real.sqrt (2 * t)

def spectralProduct (t e w : ℝ) : ℝ :=
  t + 2 + 2 * e ^ 2 +
    ((1 + e ^ 2 / 2) ^ 2 + (w + e ^ 2 / 2) ^ 2) / t +
    ((1 + e ^ 2 / 2) ^ 2 + (w - e ^ 2 / 2) ^ 2) / 2

def highRoot (t e w : ℝ) : ℝ :=
  (spectralSum t e w + Real.sqrt ((spectralSum t e w) ^ 2 - 4 * spectralProduct t e w)) / 2

def lowRoot (t e w : ℝ) : ℝ :=
  (spectralSum t e w - Real.sqrt ((spectralSum t e w) ^ 2 - 4 * spectralProduct t e w)) / 2

/-- The positive branch of the solution of U + 1/U = r for r > 2. -/
def spectralArgument (r : ℝ) : ℝ := (r + Real.sqrt (r ^ 2 - 4)) / 2

def spectralLog (r : ℝ) : ℝ := Real.log (spectralArgument r)

def energy (t e w : ℝ) : ℝ :=
  2 * (spectralLog (highRoot t e w) ^ 2 + spectralLog (lowRoot t e w) ^ 2)

/-- Direct differentiation of log((r + √(r² - 4))/2) on the regular branch. -/
theorem spectralLog_hasDerivAt {r : ℝ} (hr : 2 < r) :
    HasDerivAt spectralLog (1 / Real.sqrt (r ^ 2 - 4)) r := by
  have hrad : 0 < r ^ 2 - 4 := by nlinarith
  have hroot := Real.sqrt_pos.mpr hrad
  have ha : spectralArgument r ≠ 0 := by unfold spectralArgument; positivity
  have hsq := (((hasDerivAt_id r).pow 2).sub_const 4).sqrt hrad.ne'
  have hd := ((hasDerivAt_id r).add hsq).div_const 2
  apply (hd.log ha).congr_deriv
  dsimp
  field_simp
  ring

private theorem twoLogEnergy_hasDerivAt {x y : ℝ → ℝ} {a dx dy : ℝ}
    (hx : HasDerivAt x dx a) (hy : HasDerivAt y dy a) :
    HasDerivAt (fun z => 2 * (x z ^ 2 + y z ^ 2)) (4 * (x a * dx + y a * dy)) a := by
  apply (((hx.pow 2).add (hy.pow 2)).const_mul 2).congr_deriv
  ring

/-- Fermat's theorem for the fiber energy gives the relation between the two logarithms. -/
theorem energy_minimum_log_ratio {t e w dx dy : ℝ}
    (hmin : IsLocalMin (energy t e) w)
    (hx : HasDerivAt (fun z => spectralLog (highRoot t e z)) dx w)
    (hy : HasDerivAt (fun z => spectralLog (lowRoot t e z)) dy w)
    (hdx : dx ≠ 0) :
    spectralLog (highRoot t e w) = (-dy / dx) * spectralLog (lowRoot t e w) := by
  have hz := hmin.hasDerivAt_eq_zero (twoLogEnergy_hasDerivAt hx hy)
  field_simp
  linarith

/-- Differentiate the stationarity relation as an equality of germs along the minimizing
branch. The derivatives of X and Y enter through their logarithmic derivatives. -/
theorem recover_logs {X Y R : ℝ → ℝ} {t dX dY dR : ℝ}
    (hX : HasDerivAt X dX t) (hY : HasDerivAt Y dY t) (hR : HasDerivAt R dR t)
    (hx : X t ≠ 0) (hy : Y t ≠ 0) (hr : dR ≠ 0)
    (hstat : (fun s => Real.log (X s)) =ᶠ[𝓝 t] (fun s => R s * Real.log (Y s))) :
    Real.log (Y t) = (dX / X t - R t * (dY / Y t)) / dR ∧
      Real.log (X t) = R t * ((dX / X t - R t * (dY / Y t)) / dR) := by
  have hd := (hX.log hx).unique ((hR.mul (hY.log hy)).congr_of_eventuallyEq hstat)
  have he : Real.log (Y t) = (dX / X t - R t * (dY / Y t)) / dR := by
    apply (eq_div_iff hr).mpr
    linarith
  exact ⟨he, hstat.eq_of_nhds.trans (congrArg (R t * ·) he)⟩

/-- The derivative of the paper's unperturbed ratio is already nonzero at t=8. -/
theorem zeroMean_ratio_derivative :
    HasDerivAt (fun t => (Real.log t + Real.log 2) / (Real.log t - Real.log 2))
      (-(1 / (16 * Real.log 2))) 8 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hd := Real.hasDerivAt_log (by norm_num : (8 : ℝ) ≠ 0)
  apply ((hd.add_const _).div (hd.sub_const _) (by dsimp; rw [h8]; linarith)).congr_deriv
  rw [h8]
  field_simp
  ring

theorem zeroMean_ratio_deriv_ne_zero :
    deriv (fun t => (Real.log t + Real.log 2) / (Real.log t - Real.log 2)) 8 ≠ 0 := by
  rw [zeroMean_ratio_derivative.deriv]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (by norm_num) hl.ne'))

/-- At zero mean, the lower spectral root is constant along the entire base fiber. -/
theorem base_roots (w : ℝ) :
    highRoot 8 0 w = 17 / 4 + w ^ 2 / 4 ∧ lowRoot 8 0 w = 5 / 2 := by
  have hs : spectralSum 8 0 w = 27 / 4 + w ^ 2 / 4 := by
    have h16 : Real.sqrt 16 = 4 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    norm_num [spectralSum, h16]
    ring
  have hp : spectralProduct 8 0 w = 85 / 8 + 5 / 8 * w ^ 2 := by
    norm_num [spectralProduct]
    ring
  have hd : (spectralSum 8 0 w) ^ 2 - 4 * spectralProduct 8 0 w = (7 / 4 + w ^ 2 / 4) ^ 2 := by
    rw [hs, hp]
    ring
  unfold highRoot lowRoot
  rw [hd, Real.sqrt_sq (by positivity), hs]
  constructor <;> ring

private def baseHigh (w : ℝ) : ℝ := 17 / 4 + w ^ 2 / 4

private theorem baseHigh_gt_two (w : ℝ) : 2 < baseHigh w := by
  unfold baseHigh
  nlinarith [sq_nonneg w]

private theorem baseHigh_deriv (w : ℝ) : HasDerivAt baseHigh (w / 2) w := by
  apply ((((hasDerivAt_id w).pow 2).div_const 4).const_add (17/4)).congr_deriv
  dsimp
  ring

private theorem baseEnergy_deriv (w : ℝ) :
    HasDerivAt (energy 8 0)
      (w * (2 * spectralLog (baseHigh w) / Real.sqrt (baseHigh w ^ 2 - 4))) w := by
  have hx := (spectralLog_hasDerivAt (baseHigh_gt_two w)).comp w (baseHigh_deriv w)
  have hy := hasDerivAt_const w (spectralLog (5 / 2))
  have heq : energy 8 0 = fun z => 2 * (spectralLog (baseHigh z) ^ 2 + spectralLog (5 / 2) ^ 2) := by
    funext z
    simp only [energy, (base_roots z).1, (base_roots z).2, baseHigh]
  rw [heq]
  apply (twoLogEnergy_hasDerivAt hx hy).congr_deriv
  dsimp
  ring

/-- Exact second derivative in the fiber coordinate for (t,e,w)=(8,0,0). -/
theorem base_hessian :
    deriv (deriv (energy 8 0)) 0 = (8 / 15) * Real.log 4 := by
  have he : deriv (energy 8 0) =
      fun w => w * (2 * spectralLog (baseHigh w) / Real.sqrt (baseHigh w ^ 2 - 4)) :=
    funext fun w => (baseEnergy_deriv w).deriv
  have hx := (spectralLog_hasDerivAt (baseHigh_gt_two 0)).comp 0 (baseHigh_deriv 0)
  have hrad : 0 < baseHigh 0 ^ 2 - 4 := by norm_num [baseHigh]
  have hd := (((baseHigh_deriv 0).pow 2).sub_const 4).sqrt hrad.ne'
  have hfactor := (hx.const_mul 2).div hd (Real.sqrt_pos.mpr hrad).ne'
  rw [he]
  apply ((hasDerivAt_id 0).mul hfactor).deriv.trans
  have hval : Real.sqrt ((17 / 4 : ℝ) ^ 2 - 4) = 15 / 4 := by
    rw [show (17 / 4 : ℝ) ^ 2 - 4 = (15 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hzero : baseHigh 0 = 17 / 4 := by norm_num [baseHigh]
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply, id_eq, zero_mul, add_zero, one_mul,
    hzero, spectralLog, spectralArgument, hval]
  norm_num
  ring

theorem base_hessian_pos : 0 < deriv (deriv (energy 8 0)) 0 := by
  rw [base_hessian]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

private def rootGap (r : ℝ) : ℝ := Real.sqrt (r ^ 2 - 4)

private theorem rootGap_pos {r : ℝ} (hr : 2 < r) : 0 < rootGap r :=
  Real.sqrt_pos.mpr (by nlinarith)

private theorem rootGap_deriv {r : ℝ} (hr : 2 < r) :
    HasDerivAt rootGap (r / rootGap r) r := by
  apply ((((hasDerivAt_id r).pow 2).sub_const 4).sqrt (by dsimp; nlinarith : r ^ 2 - 4 ≠ 0)).congr_deriv
  dsimp [rootGap]
  ring

theorem spectralLog_pos {r : ℝ} (hr : 2 < r) : 0 < spectralLog r := by
  apply Real.log_pos
  unfold spectralArgument
  linarith [Real.sqrt_nonneg (r ^ 2 - 4)]

private theorem spectralLog_continuousOn : ContinuousOn spectralLog (Set.Ici 2) := by
  intro r hr
  have harg : Continuous spectralArgument := by unfold spectralArgument; fun_prop
  have hn : spectralArgument r ≠ 0 := by
    unfold spectralArgument
    have : 2 ≤ r := hr
    positivity
  exact (harg.continuousAt.log hn).continuousWithinAt

private theorem spectralLog_inequalities {r : ℝ} (hr : 2 < r) :
    rootGap r < r * spectralLog r ∧ 4 * spectralLog r < r * rootGap r := by
  have hg : Continuous rootGap := by unfold rootGap; fun_prop
  have hbase : spectralLog 2 = 0 := by norm_num [spectralLog, spectralArgument]
  have hgbase : rootGap 2 = 0 := by norm_num [rootGap]
  have hin {q : ℝ} (hq : q ∈ interior (Set.Ici (2 : ℝ))) : 2 < q := by
    simpa only [interior_Ici, Set.mem_Ioi] using hq
  constructor
  · have hm : StrictMonoOn (fun q => q * spectralLog q - rootGap q) (Set.Ici 2) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 2)
        ((continuousOn_id.mul spectralLog_continuousOn).sub hg.continuousOn)
      intro q hq
      have h := hin hq
      have hd := ((hasDerivAt_id q).mul (spectralLog_hasDerivAt h)).sub (rootGap_deriv h)
      change 0 < deriv (id * spectralLog - rootGap) q
      rw [hd.deriv]
      change 0 < 1 * spectralLog q + q * (1 / rootGap q) - q / rootGap q
      linarith [spectralLog_pos h, show q * (1 / rootGap q) = q / rootGap q by ring]
    have := hm (a := 2) (b := r) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
    simpa [hbase, hgbase, sub_pos] using this
  · have hm : StrictMonoOn (fun q => q * rootGap q - 4 * spectralLog q) (Set.Ici 2) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 2)
        ((continuousOn_id.mul hg.continuousOn).sub (continuousOn_const.mul spectralLog_continuousOn))
      intro q hq
      have h := hin hq
      have hd := ((hasDerivAt_id q).mul (rootGap_deriv h)).sub ((spectralLog_hasDerivAt h).const_mul 4)
      change 0 < deriv (id * rootGap - (fun y => 4 * spectralLog y)) q
      rw [hd.deriv]
      change 0 < 1 * rootGap q + q * (q / rootGap q) - 4 * (1 / rootGap q)
      have hsq : rootGap q ^ 2 = q ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
      have hp := rootGap_pos h
      field_simp
      nlinarith [sq_pos_of_pos hp]
    have := hm (a := 2) (b := r) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
    simpa [hbase, hgbase, sub_pos] using this

private def slope (r : ℝ) : ℝ := spectralLog r / rootGap r

/-- The two sign inequalities used to localize the critical fiber coordinate.
The common factor 2 in the derivative of the squared spectral logarithm is omitted. -/
private theorem slope_order {x y : ℝ} (hy : 2 < y) (hxy : y < x) :
    slope x < slope y ∧ y * slope y < x * slope x := by
  have hs {r : ℝ} (hr : 2 < r) := (spectralLog_hasDerivAt hr).div (rootGap_deriv hr) (rootGap_pos hr).ne'
  have hi {r : ℝ} (hr : r ∈ interior (Set.Ioi (2 : ℝ))) : 2 < r :=
    interior_subset hr
  have hc : ContinuousOn slope (Set.Ioi 2) :=
    fun _ hr => (hs hr).continuousAt.continuousWithinAt
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ioi 2) hc _ hy (hy.trans hxy) hxy
    intro r hri
    have hr := hi hri
    have hp := rootGap_pos hr
    have hz := (spectralLog_inequalities hr).1
    change deriv (spectralLog / rootGap) r < 0
    rw [(hs hr).deriv]
    change (1 / rootGap r * rootGap r - spectralLog r * (r / rootGap r)) / rootGap r ^ 2 < 0
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hp)
    field_simp
    linarith
  · apply strictMonoOn_of_deriv_pos (convex_Ioi 2) (continuousOn_id.mul hc) _ hy (hy.trans hxy) hxy
    intro r hri
    have hr := hi hri
    have hp := rootGap_pos hr
    have hz := (spectralLog_inequalities hr).2
    have hsq : rootGap r ^ 2 = r ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    change 0 < deriv (id * (spectralLog / rootGap)) r
    rw [((hasDerivAt_id r).mul (hs hr)).deriv]
    change 0 < 1 * (spectralLog r / rootGap r) + r *
      ((1 / rootGap r * rootGap r - spectralLog r * (r / rootGap r)) / rootGap r ^ 2)
    field_simp
    nlinarith [congrArg (spectralLog r * ·) hsq]

/-- Signs of the two invariant derivatives of the spectral energy, independent
of how the eigenvalue pair arises. -/
theorem spectral_slopes_ordered {x y : ℝ} (hy : 2 < y) (hxy : y < x) :
    spectralLog x / Real.sqrt (x^2-4) < spectralLog y / Real.sqrt (y^2-4) ∧
    y*(spectralLog y / Real.sqrt (y^2-4)) < x*(spectralLog x / Real.sqrt (x^2-4)) :=
  slope_order hy hxy

def sumSlope (t w : ℝ) : ℝ := 2 * w / Real.sqrt (2 * t)

def productSlope (t e w : ℝ) : ℝ :=
  (1 / t - 1 / 2) * e ^ 2 + 2 * (1 / t + 1 / 2) * w

theorem spectralSum_deriv (t e w : ℝ) :
    HasDerivAt (spectralSum t e) (sumSlope t w) w := by
  apply (((((hasDerivAt_id w).pow 2).const_add _).div_const _)).congr_deriv
  simp [sumSlope]

theorem spectralProduct_deriv (t e w : ℝ) :
    HasDerivAt (spectralProduct t e) (productSlope t e w) w := by
  have hd₁ := (((((hasDerivAt_id w).add_const (e ^ 2 / 2)).pow 2).const_add
    ((1 + e ^ 2 / 2) ^ 2)).div_const t).const_add (t + 2 + 2 * e ^ 2)
  have hd₂ := ((((hasDerivAt_id w).sub_const (e ^ 2 / 2)).pow 2).const_add
    ((1 + e ^ 2 / 2) ^ 2)).div_const 2
  apply (hd₁.add hd₂).congr_deriv
  dsimp [productSlope]
  ring

/-- Differentiation of the two explicit spectral roots in the fiber coordinate. -/
theorem regular_root_derivatives {t e w : ℝ} (hxy : lowRoot t e w < highRoot t e w) :
    let x := highRoot t e w
    let y := lowRoot t e w
    let dS := sumSlope t w
    let dP := productSlope t e w
    HasDerivAt (highRoot t e) ((x * dS - dP) / (x - y)) w ∧
      HasDerivAt (lowRoot t e) ((dP - y * dS) / (x - y)) w := by
  let S := spectralSum t e w
  let P := spectralProduct t e w
  have hD : 0 < Real.sqrt (S ^ 2 - 4 * P) := by
    unfold highRoot lowRoot at hxy
    dsimp [S, P]
    linarith
  have hsum := spectralSum_deriv t e w
  have hprod := spectralProduct_deriv t e w
  have hd := ((hsum.pow 2).sub (hprod.const_mul 4)).sqrt (Real.sqrt_pos.mp hD).ne'
  have hgap : highRoot t e w - lowRoot t e w = Real.sqrt (S ^ 2 - 4 * P) := by
    dsimp [highRoot, lowRoot, S, P]
    ring
  dsimp only
  rw [hgap]
  constructor
  · apply ((hsum.add hd).div_const 2).congr_deriv
    change (sumSlope t w + (2 * S ^ 1 * sumSlope t w - 4 * productSlope t e w) /
      (2 * Real.sqrt (S ^ 2 - 4 * P))) / 2 =
      ((S + Real.sqrt (S ^ 2 - 4 * P)) / 2 * sumSlope t w - productSlope t e w) /
        Real.sqrt (S ^ 2 - 4 * P)
    field_simp
    ring
  · apply ((hsum.sub hd).div_const 2).congr_deriv
    change (sumSlope t w - (2 * S ^ 1 * sumSlope t w - 4 * productSlope t e w) /
      (2 * Real.sqrt (S ^ 2 - 4 * P))) / 2 =
      (productSlope t e w - (S - Real.sqrt (S ^ 2 - 4 * P)) / 2 * sumSlope t w) /
        Real.sqrt (S ^ 2 - 4 * P)
    field_simp
    ring

private theorem regular_energy_derivative {t e w : ℝ} (hy : 2 < lowRoot t e w)
    (hxy : lowRoot t e w < highRoot t e w) :
    let x := highRoot t e w
    let y := lowRoot t e w
    HasDerivAt (energy t e) (4 / (x - y) *
      ((x * slope x - y * slope y) * sumSlope t w + (slope y - slope x) * productSlope t e w)) w := by
  obtain ⟨hdx, hdy⟩ := regular_root_derivatives hxy
  apply (twoLogEnergy_hasDerivAt ((spectralLog_hasDerivAt (hy.trans hxy)).comp w hdx)
    ((spectralLog_hasDerivAt hy).comp w hdy)).congr_deriv
  dsimp [slope, rootGap]
  ring

/-- The exact confinement interval for every regular critical point on the perturbed slice. -/
theorem critical_point_confined {t e w : ℝ} (ht : 2 < t) (he : e ≠ 0)
    (hy : 2 < lowRoot t e w) (hxy : lowRoot t e w < highRoot t e w)
    (hcrit : deriv (energy t e) w = 0) :
    0 < w ∧ w < e ^ 2 * (t - 2) / (2 * (t + 2)) := by
  let x := highRoot t e w
  let y := lowRoot t e w
  have hder := (regular_energy_derivative hy hxy).deriv
  have ho := slope_order hy hxy
  have hA : 0 < x * slope x - y * slope y := sub_pos.mpr ho.2
  have hB : 0 < slope y - slope x := sub_pos.mpr ho.1
  have hgap : 0 < 4 / (x - y) := div_pos (by norm_num) (sub_pos.mpr hxy)
  have hzero : (x * slope x - y * slope y) * sumSlope t w +
      (slope y - slope x) * productSlope t e w = 0 :=
    (mul_eq_zero.mp (hder.symm.trans hcrit)).resolve_left hgap.ne'
  have ht0 : 0 < t := by linarith
  have hroot : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hp : productSlope t e w = (2 * (t + 2) * w - e ^ 2 * (t - 2)) / (2 * t) := by
    unfold productSlope
    field_simp
    ring
  have hw : 0 < w := by
    by_contra! hh
    have hs : sumSlope t w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hroot.le
    have hpn : productSlope t e w < 0 := by
      rw [hp]
      apply div_neg_of_neg_of_pos _ (by positivity)
      exact sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh)
        (mul_pos he2 (by linarith)))
    linarith [mul_nonpos_of_nonneg_of_nonpos hA.le hs, mul_neg_of_pos_of_neg hB hpn]
  refine ⟨hw, ?_⟩
  apply (lt_div_iff₀ (by positivity : 0 < 2 * (t + 2))).mpr
  by_contra! hh
  have hs : 0 < sumSlope t w := div_pos (by positivity) hroot
  have hpn : 0 ≤ productSlope t e w := by
    rw [hp]
    apply div_nonneg _ (by positivity)
    linarith
  linarith [mul_pos hA hs, mul_nonneg hB.le hpn]

/-- Evaluate the spectral quadratic at q and collect powers of the fiber coordinate. -/
private def testA (q t : ℝ) : ℝ := 1 / t + 1 / 2 - q / Real.sqrt (2 * t)
private def testB (t e : ℝ) : ℝ := (1 / t - 1 / 2) * e ^ 2
private def testC (q t e : ℝ) : ℝ := q ^ 2 - q * spectralSum t e 0 + spectralProduct t e 0

private theorem spectral_test (q t e w : ℝ) :
    q ^ 2 - q * spectralSum t e w + spectralProduct t e w =
      testA q t * w ^ 2 + testB t e * w + testC q t e := by
  unfold testA testB testC spectralSum spectralProduct
  ring

set_option maxHeartbeats 600000 in
private theorem test_continuous (q : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => testA q p.1) (8, 0) ∧
    ContinuousAt (fun p : ℝ × ℝ => testB p.1 p.2) (8, 0) ∧
    ContinuousAt (fun p : ℝ × ℝ => testC q p.1 p.2) (8, 0) := by
  have h16 : Real.sqrt 16 = 4 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  unfold testA testB testC spectralSum spectralProduct
  constructor
  · fun_prop (disch := norm_num [h16])
  constructor <;> fun_prop (disch := norm_num [h16])

private theorem quadratic_pos_of_discriminant_neg {a b c : ℝ} (ha : 0 < a)
    (hd : b ^ 2 < 4 * a * c) (w : ℝ) : 0 < a * w ^ 2 + b * w + c := by
  apply pos_of_mul_pos_right (a := 4 * a) _ (by positivity)
  nlinarith [sq_nonneg (2 * a * w + b)]

/-- The spectral roots stay regular on the entire real fiber for all nearby parameters.
Evaluating the polynomial at 2 and 3 separates its roots uniformly in w. -/
theorem eventually_regular :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), ∀ w,
      2 < lowRoot p.1 p.2 w ∧ lowRoot p.1 p.2 w < 3 ∧ 3 < highRoot p.1 p.2 w := by
  have h16 : Real.sqrt 16 = 4 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have ha₂ : 0 < testA 2 8 := by norm_num [testA, h16]
  have ha₃ : testA 3 8 < 0 := by norm_num [testA, h16]
  have hd₂ : (testB 8 0) ^ 2 < 4 * testA 2 8 * testC 2 8 0 := by
    norm_num [testA, testB, testC, spectralSum, spectralProduct, h16]
  have hd₃ : (testB 8 0) ^ 2 < 4 * testA 3 8 * testC 3 8 0 := by
    norm_num [testA, testB, testC, spectralSum, spectralProduct, h16]
  obtain ⟨hA₂, hB, hC₂⟩ := test_continuous 2
  obtain ⟨hA₃, _, hC₃⟩ := test_continuous 3
  filter_upwards [continuousAt_const.eventually_lt hA₂ ha₂, hA₃.eventually_lt continuousAt_const ha₃,
    (hB.pow 2).eventually_lt ((continuousAt_const.mul hA₂).mul hC₂) hd₂,
    (hB.pow 2).eventually_lt ((continuousAt_const.mul hA₃).mul hC₃) hd₃] with p ha₂ ha₃ hd₂ hd₃ w
  let S := spectralSum p.1 p.2 w
  let P := spectralProduct p.1 p.2 w
  let D := Real.sqrt (S ^ 2 - 4 * P)
  have h2 : 0 < 2 ^ 2 - 2 * S + P := by
    rw [spectral_test]
    exact quadratic_pos_of_discriminant_neg ha₂ hd₂ w
  have h3 : 3 ^ 2 - 3 * S + P < 0 := by
    rw [spectral_test]
    have hh := quadratic_pos_of_discriminant_neg (a := -(testA 3 p.1)) (b := -(testB p.1 p.2))
      (c := -(testC 3 p.1 p.2)) (by exact neg_pos.mpr ha₃) (by dsimp at hd₃; nlinarith) w
    linarith
  have hd : 0 < S ^ 2 - 4 * P := by nlinarith [sq_nonneg (S - 6)]
  have hdsq : D ^ 2 = S ^ 2 - 4 * P := Real.sq_sqrt hd.le
  have hdpos : 0 < D := Real.sqrt_pos.mpr hd
  have hL : (S - D) / 2 < 3 := by
    by_contra! hbad
    nlinarith [mul_nonneg (show 0 ≤ S - 6 - D by linarith) (show 0 ≤ S - 6 + D by linarith)]
  have hH : 3 < (S + D) / 2 := by
    by_contra! hbad
    nlinarith [mul_nonneg (show 0 ≤ 6 - S - D by linarith) (show 0 ≤ 6 - S + D by linarith)]
  refine ⟨?_, hL, hH⟩
  change 2 < (S - D) / 2
  by_contra! hbad
  nlinarith [mul_nonneg (show 0 ≤ 4 - S + D by linarith) (show 0 ≤ S + D - 4 by linarith)]

theorem eventually_critical_point_confined :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 → ∀ w, deriv (energy p.1 p.2) w = 0 →
      0 < w ∧ w < p.2 ^ 2 * (p.1 - 2) / (2 * (p.1 + 2)) := by
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), 2 < p.1 := continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [eventually_regular, ht] with p hreg ht he w hcrit
  obtain ⟨hy, hy3, hx3⟩ := hreg w
  exact critical_point_confined ht he hy (hy3.trans hx3) hcrit

open scoped ContDiff
private abbrev Parameters := ℝ × ℝ
private abbrev Inputs := Parameters × ℝ
private abbrev basePoint : Inputs := ((8, 0), 0)

private theorem spectralLogs_contDiff_base :
    ContDiffAt ℝ ω (fun z : Inputs => spectralLog (highRoot z.1.1 z.1.2 z.2)) basePoint ∧
    ContDiffAt ℝ ω (fun z : Inputs => spectralLog (lowRoot z.1.1 z.1.2 z.2)) basePoint := by
  let S (z : Inputs) := spectralSum z.1.1 z.1.2 z.2
  let P (z : Inputs) := spectralProduct z.1.1 z.1.2 z.2
  let x (z : Inputs) := highRoot z.1.1 z.1.2 z.2
  let y (z : Inputs) := lowRoot z.1.1 z.1.2 z.2
  have h16 : Real.sqrt 16 = 4 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hS : ContDiffAt ℝ ω S basePoint := by
    unfold S spectralSum
    fun_prop (disch := norm_num [h16])
  have hP : ContDiffAt ℝ ω P basePoint := by
    unfold P spectralProduct
    fun_prop (disch := norm_num)
  have hD : S basePoint ^ 2 - 4 * P basePoint ≠ 0 := by
    change spectralSum 8 0 0 ^ 2 - 4 * spectralProduct 8 0 0 ≠ 0
    norm_num [spectralSum, spectralProduct, h16]
  have hroot := ((hS.pow 2).sub (contDiffAt_const.mul hP)).sqrt hD
  have hx : ContDiffAt ℝ ω x basePoint := (hS.add hroot).div_const 2
  have hy : ContDiffAt ℝ ω y basePoint := (hS.sub hroot).div_const 2
  have hlog {r : ℝ} (hr : 2 < r) : ContDiffAt ℝ ω spectralLog r := by
    have hr' : r ^ 2 - 4 ≠ 0 := by nlinarith
    have ha : spectralArgument r ≠ 0 := by unfold spectralArgument; positivity
    exact ((contDiffAt_id.add (((contDiffAt_id.pow 2).sub contDiffAt_const).sqrt hr')).div_const 2).log ha
  obtain ⟨hx₀, hy₀⟩ := base_roots 0
  have hx' : 2 < x basePoint := by change 2 < highRoot 8 0 0; rw [hx₀]; norm_num
  have hy' : 2 < y basePoint := by change 2 < lowRoot 8 0 0; rw [hy₀]; norm_num
  exact ⟨(hlog hx').comp basePoint hx, (hlog hy').comp basePoint hy⟩

private theorem energy_contDiff_base :
    ContDiffAt ℝ ω (fun z : Inputs => energy z.1.1 z.1.2 z.2) basePoint := by
  obtain ⟨hx, hy⟩ := spectralLogs_contDiff_base
  exact contDiffAt_const.mul ((hx.pow 2).add (hy.pow 2))

private def fiberGradient (z : Inputs) : ℝ := deriv (energy z.1.1 z.1.2) z.2

/-- Partial differentiation in the fiber variable preserves real analyticity. -/
private theorem partial_contDiff_base {f : Inputs → ℝ} (hf : ContDiffAt ℝ ω f basePoint) :
    ContDiffAt ℝ ω (fun z : Inputs => deriv (fun w => f (z.1, w)) z.2) basePoint := by
  have hcomp : ContDiffAt ℝ ω (fun p : Inputs × ℝ => f (p.1.1, p.2)) (basePoint, basePoint.2) :=
    hf.comp (f := fun p : Inputs × ℝ => (p.1.1, p.2)) (basePoint, basePoint.2) (by fun_prop)
  have hd : ContDiffAt ℝ ω (fun z : Inputs => fderiv ℝ (fun w => f (z.1, w)) z.2) basePoint :=
    hcomp.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  change ContDiffAt ℝ ω (fun z : Inputs => (fderiv ℝ (fun w => f (z.1, w)) z.2) 1) basePoint
  exact hd.clm_apply contDiffAt_const

private theorem scalar_invertible {A : ℝ →L[ℝ] ℝ} (ha : A 1 ≠ 0) : A.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext_ring
    change A ((A 1)⁻¹ • (1 : ℝ)) = 1
    rw [map_smul]
    simp [ha]
  · apply ContinuousLinearMap.ext_ring
    simp [ha]

/-- There is a jointly analytic branch of critical fiber coordinates, locally unique
in the parameters (t,e) and fiber coordinate w. The fiber Hessian is positive nearby. -/
theorem analytic_local_branch :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8, 0) ∧ g (8, 0) = 0 ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), deriv (energy p.1 p.2) (g p) = 0) ∧
      (∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((8, 0), 0),
        (deriv (energy z.1.1 z.1.2) z.2 = 0 ↔ g z.1 = z.2) ∧
        0 < deriv (deriv (energy z.1.1 z.1.2)) z.2) := by
  have hg : ContDiffAt ℝ ω fiberGradient basePoint := partial_contDiff_base energy_contDiff_base
  have hh := partial_contDiff_base hg
  have hpath : HasFDerivAt (fun w : ℝ => ((8, 0), w) : ℝ → Inputs)
      (ContinuousLinearMap.inr ℝ Parameters ℝ) 0 := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) ((8, 0) : Parameters) (0 : ℝ)).prodMk (hasFDerivAt_id 0) using 1
  have hder := ((hg.differentiableAt (by simp)).hasFDerivAt.comp 0 hpath).hasDerivAt.deriv
  have hinv : (fderiv ℝ fiberGradient basePoint ∘L ContinuousLinearMap.inr ℝ Parameters ℝ).IsInvertible := by
    apply scalar_invertible
    rw [← hder]
    exact base_hessian_pos.ne'
  have hzero : fiberGradient basePoint = 0 := by
    simpa [fiberGradient] using (baseEnergy_deriv 0).deriv
  refine ⟨hg.implicitFunction (by simp) hinv, (hg.contDiffAt_implicitFunction (by simp) hinv).analyticAt,
    hg.implicitFunction_apply_self _ _, ?_, ?_⟩
  · filter_upwards [hg.eventually_apply_implicitFunction (by simp) hinv] with p hz
    exact hz.trans hzero
  · have hhpos := continuousAt_const.eventually_lt hh.continuousAt base_hessian_pos
    filter_upwards [hg.eventually_apply_eq_iff_implicitFunction (by simp) hinv, hhpos] with z hz hp
    rw [hzero] at hz
    exact ⟨hz, hp⟩

/-- Coercivity of the actual spectral energy in both directions of the real fiber. -/
theorem energy_coercive {t : ℝ} (e : ℝ) (ht : 0 < t) :
    Tendsto (energy t e) (cocompact ℝ) atTop := by
  have hsq : Tendsto (fun w : ℝ => w ^ 2) (cocompact ℝ) atTop := by
    simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  have hs : Tendsto (spectralSum t e) (cocompact ℝ) atTop :=
    (tendsto_atTop_add_const_left _ _ hsq).atTop_div_const (Real.sqrt_pos.mpr (by positivity))
  have hx : Tendsto (highRoot t e) (cocompact ℝ) atTop := by
    apply tendsto_atTop_mono _ (hs.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    intro w
    unfold highRoot
    linarith [Real.sqrt_nonneg ((spectralSum t e w) ^ 2 - 4 * spectralProduct t e w)]
  have harg : Tendsto (fun w => spectralArgument (highRoot t e w)) (cocompact ℝ) atTop := by
    apply tendsto_atTop_mono _ (hx.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    intro w
    unfold spectralArgument
    linarith [Real.sqrt_nonneg ((highRoot t e w) ^ 2 - 4)]
  have hl : Tendsto (fun w => spectralLog (highRoot t e w)) (cocompact ℝ) atTop :=
    Real.tendsto_log_atTop.comp harg
  apply tendsto_atTop_mono _ ((tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp hl)
  intro w
  change spectralLog (highRoot t e w) ^ 2 ≤ 2 * (spectralLog (highRoot t e w) ^ 2 + spectralLog (lowRoot t e w) ^ 2)
  nlinarith [sq_nonneg (spectralLog (highRoot t e w)), sq_nonneg (spectralLog (lowRoot t e w))]

/-- On the perturbed witness, the analytic branch supplies the unique critical point and
the unique global minimum on the full fiber, with positive second derivative. -/
theorem analytic_minimizer :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8, 0) ∧ g (8, 0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 →
        (∀ w, deriv (energy p.1 p.2) w = 0 ↔ w = g p) ∧
        (∀ w, energy p.1 p.2 (g p) ≤ energy p.1 p.2 w) ∧
        (∀ w, energy p.1 p.2 w = energy p.1 p.2 (g p) ↔ w = g p) ∧
        0 < deriv (deriv (energy p.1 p.2)) (g p) := by
  obtain ⟨g, hg, hg0, hcritical, hlocal⟩ := analytic_local_branch
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hlocal
  obtain ⟨l, r, ⟨hl, hr⟩, hbox⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let c (p : ℝ × ℝ) := p.2 ^ 2 * (p.1 - 2) / (2 * (p.1 + 2))
  have hc : ContinuousAt c (8, 0) := by unfold c; fun_prop (disch := norm_num)
  have hcr : c (8, 0) < r := by simpa [c] using hr
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [hU, hcritical, eventually_regular, eventually_critical_point_confined,
    hc.eventually_lt continuousAt_const hcr, ht] with p hp hgcrit hreg hconf hc ht he
  have hchart {w : ℝ} (hw : deriv (energy p.1 p.2) w = 0) :
      (deriv (energy p.1 p.2) w = 0 ↔ g p = w) ∧ 0 < deriv (deriv (energy p.1 p.2)) w := by
    obtain ⟨hw₀, hwc⟩ := hconf he w hw
    exact hUV (a := (p, w)) ⟨hp, hbox ⟨hl.trans hw₀, hwc.trans hc⟩⟩
  have huniq (w : ℝ) : deriv (energy p.1 p.2) w = 0 ↔ w = g p :=
    ⟨fun hw => ((hchart hw).1.mp hw).symm, fun hw => hw ▸ hgcrit⟩
  have hcontinuous : Continuous (energy p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    obtain ⟨hy, hyl, hxl⟩ := hreg w
    exact (regular_energy_derivative hy (hyl.trans hxl)).continuousAt
  obtain ⟨m, hm⟩ := hcontinuous.exists_forall_le (energy_coercive p.2 ht)
  have hmincrit {w : ℝ} (h : ∀ v, energy p.1 p.2 w ≤ energy p.1 p.2 v) :
      w = g p := (huniq w).mp (IsLocalMin.deriv_eq_zero (Eventually.of_forall h))
  have heMin : ∀ w, energy p.1 p.2 (g p) ≤ energy p.1 p.2 w := hmincrit hm ▸ hm
  refine ⟨huniq, heMin, ?_, (hchart hgcrit).2⟩
  intro w
  exact ⟨fun h => hmincrit (fun v => h ▸ heMin v), fun h => congrArg (energy p.1 p.2) h⟩

/-- Squared fiber terms vanish to first order at the centered endpoint. Consequently the
two logarithm derivatives at t=8 are independent of the derivative of the fiber path. -/
theorem base_spectral_log_derivatives {w : ℝ → ℝ} {dw : ℝ} (hw : HasDerivAt w dw 8) (hw0 : w 8 = 0) :
    HasDerivAt (fun t => spectralLog (highRoot t 0 (w t))) (1 / 16) 8 ∧
    HasDerivAt (fun t => spectralLog (lowRoot t 0 (w t))) (1 / 16) 8 := by
  have h16 : Real.sqrt 16 = 4 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hw2 : HasDerivAt (fun s => w s ^ 2) 0 8 :=
    (hw.pow 2).congr_deriv (by rw [hw0]; norm_num)
  have hS : HasDerivAt (fun t => spectralSum t 0 (w t)) (21 / 64) 8 := by
    have hnum := (((hasDerivAt_id (8 : ℝ)).add_const 1).mul_const 3).add hw2
    have hden := ((hasDerivAt_id (8 : ℝ)).const_mul 2).sqrt (by norm_num)
    have hd := hnum.div hden (by norm_num [h16])
    convert! hd using 1
    · ext t
      simp [spectralSum]
    · norm_num [hw0, h16]
  have hP : HasDerivAt (fun t => spectralProduct t 0 (w t)) (63 / 64) 8 := by
    have hn := hw2.const_add 1
    have hd := (((hasDerivAt_id (8 : ℝ)).add_const 2).add (hn.div (hasDerivAt_id 8) (by norm_num))).add
      (hn.div_const 2)
    convert! hd using 1
    · ext t
      simp [spectralProduct]
    · norm_num [hw0]
  have hS₀ : spectralSum 8 0 (w 8) = 27 / 4 := by rw [hw0]; norm_num [spectralSum, h16]
  have hP₀ : spectralProduct 8 0 (w 8) = 85 / 8 := by rw [hw0]; norm_num [spectralProduct]
  have hΔ := ((hS.pow 2).sub (hP.const_mul 4)).sqrt (by dsimp; rw [hS₀, hP₀]; norm_num)
  have hd0 : Real.sqrt ((27 / 4 : ℝ) ^ 2 - 4 * (85 / 8)) = 7 / 4 := by
    rw [show (27 / 4 : ℝ) ^ 2 - 4 * (85 / 8) = (7 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hD : HasDerivAt (fun t => Real.sqrt ((spectralSum t 0 (w t)) ^ 2 - 4 * spectralProduct t 0 (w t)))
      (9 / 64) 8 := by
    apply hΔ.congr_deriv
    simp only [Pi.pow_apply, Pi.sub_apply, hS₀, hP₀, hd0]
    norm_num
  have hx : HasDerivAt (fun t => highRoot t 0 (w t)) (15 / 64) 8 :=
    ((hS.add hD).div_const 2).congr_deriv (by norm_num)
  have hy : HasDerivAt (fun t => lowRoot t 0 (w t)) (3 / 32) 8 :=
    ((hS.sub hD).div_const 2).congr_deriv (by norm_num)
  have hx₀ : highRoot 8 0 (w 8) = 17 / 4 := by simpa [hw0] using (base_roots 0).1
  have hy₀ : lowRoot 8 0 (w 8) = 5 / 2 := by simpa [hw0] using (base_roots 0).2
  constructor
  · apply ((spectralLog_hasDerivAt (by rw [hx₀]; norm_num)).comp 8 hx).congr_deriv
    rw [hx₀, show (17 / 4 : ℝ) ^ 2 - 4 = (15 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · apply ((spectralLog_hasDerivAt (by rw [hy₀]; norm_num)).comp 8 hy).congr_deriv
    rw [hy₀, show (5 / 2 : ℝ) ^ 2 - 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

def branchRatio (g : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  spectralLog (highRoot p.1 p.2 (g p)) / spectralLog (lowRoot p.1 p.2 (g p))

private theorem base_logs :
    spectralLog (highRoot 8 0 0) = 2 * Real.log 2 ∧
    spectralLog (lowRoot 8 0 0) = Real.log 2 := by
  obtain ⟨hx, hy⟩ := base_roots 0
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hx
  simp only [hx, hy, spectralLog, spectralArgument]
  rw [show (17 / 4 : ℝ) ^ 2 - 4 = (15 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (5 / 2 : ℝ) ^ 2 - 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem branchRatio_base_derivative {g : (ℝ × ℝ) → ℝ} (hg : AnalyticAt ℝ g (8, 0)) (hg0 : g (8, 0) = 0) :
    HasDerivAt (fun t => branchRatio g (t, 0)) (-(1 / (16 * Real.log 2))) 8 := by
  have hpath : DifferentiableAt ℝ (fun t : ℝ => (t, (0 : ℝ))) 8 := by fun_prop
  have hw := (hg.differentiableAt.comp 8 hpath).hasDerivAt
  obtain ⟨hx, hy⟩ := base_spectral_log_derivatives hw hg0
  obtain ⟨hX, hY⟩ := base_logs
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (hx.div hy (by dsimp; rw [hg0, hY]; exact hl.ne')).congr_deriv
  dsimp
  rw [hg0, hX, hY]
  field_simp
  ring

theorem logs_on_branch_contDiff {g : Parameters → ℝ} (hg : AnalyticAt ℝ g (8, 0))
    (hg0 : g (8, 0) = 0) :
    ContDiffAt ℝ ω (fun p : Parameters => spectralLog (highRoot p.1 p.2 (g p))) (8, 0) ∧
    ContDiffAt ℝ ω (fun p : Parameters => spectralLog (lowRoot p.1 p.2 (g p))) (8, 0) := by
  have hcomp : ContDiffAt ℝ ω (fun p : Parameters => (p, g p)) (8, 0) :=
    contDiffAt_id.prodMk hg.contDiffAt
  have hp : (((8, 0) : Parameters), g (8, 0)) = basePoint := by rw [hg0]
  obtain ⟨hx, hy⟩ := spectralLogs_contDiff_base
  rw [← hp] at hx hy
  exact ⟨hx.comp (f := fun p : Parameters => (p, g p)) (8, 0) hcomp,
    hy.comp (f := fun p : Parameters => (p, g p)) (8, 0) hcomp⟩

/-- The nonzero derivative persists jointly under small perturbations of the parameters. -/
theorem eventually_branchRatio_deriv_ne_zero {g : (ℝ × ℝ) → ℝ} (hg : AnalyticAt ℝ g (8, 0))
    (hg0 : g (8, 0) = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), deriv (fun t => branchRatio g (t, p.2)) p.1 ≠ 0 := by
  obtain ⟨hx, hy⟩ := logs_on_branch_contDiff hg hg0
  have hRatio : ContDiffAt ℝ ω (branchRatio g) (8, 0) := by
    apply hx.div hy
    dsimp
    rw [hg0, base_logs.2]
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hcomp : ContDiffAt ℝ ω (fun z : Parameters × ℝ => branchRatio g (z.2, z.1.2)) ((8, 0), 8) :=
    hRatio.comp (f := fun z : Parameters × ℝ => (z.2, z.1.2)) ((8, 0), 8) (by fun_prop)
  have hd : ContDiffAt ℝ ω (fun z : Parameters => fderiv ℝ (fun t => branchRatio g (t,z.2)) z.1) (8, 0) :=
    hcomp.fderiv (g := Prod.fst) contDiffAt_fst (by simp)
  have hcont : ContinuousAt (fun z : Parameters => deriv (fun t => branchRatio g (t, z.2)) z.1) (8, 0) :=
    (hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  apply hcont.eventually_ne
  rw [(branchRatio_base_derivative hg hg0).deriv]
  exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne'))

/-- The ratio from the paper's stationarity equation, expressed purely in roots, their
quadratic-invariant slopes, and square roots. -/
def algebraicRatio (t e w : ℝ) : ℝ :=
  let x := highRoot t e w
  let y := lowRoot t e w
  let dS := sumSlope t w
  let dP := productSlope t e w
  (-(((dP - y * dS) / (x - y)) / Real.sqrt (y ^ 2 - 4))) /
    (((x * dS - dP) / (x - y)) / Real.sqrt (x ^ 2 - 4))

/-- At a regular critical point, the ratio of logarithms is the explicit algebraic ratio. -/
theorem critical_ratio {t e w : ℝ} (ht : 2 < t) (he : e ≠ 0) (hy : 2 < lowRoot t e w)
    (hxy : lowRoot t e w < highRoot t e w) (hcrit : deriv (energy t e) w = 0) :
    spectralLog (highRoot t e w) = algebraicRatio t e w * spectralLog (lowRoot t e w) := by
  obtain ⟨hw, hc⟩ := critical_point_confined ht he hy hxy hcrit
  have ht0 : 0 < t := by linarith
  have hS : 0 < sumSlope t w := div_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hP : productSlope t e w < 0 := by
    have hc' := (lt_div_iff₀ (by positivity : 0 < 2 * (t + 2))).mp hc
    unfold productSlope
    field_simp
    linarith
  obtain ⟨hx', hy'⟩ := regular_root_derivatives hxy
  let x := highRoot t e w
  let y := lowRoot t e w
  let dx := ((x * sumSlope t w - productSlope t e w) / (x - y)) / Real.sqrt (x ^ 2 - 4)
  let dy := ((productSlope t e w - y * sumSlope t w) / (x - y)) / Real.sqrt (y ^ 2 - 4)
  have hdX : HasDerivAt (fun z => spectralLog (highRoot t e z)) dx w :=
    ((spectralLog_hasDerivAt (hy.trans hxy)).comp w hx').congr_deriv (by dsimp [dx]; ring)
  have hdY : HasDerivAt (fun z => spectralLog (lowRoot t e z)) dy w :=
    ((spectralLog_hasDerivAt hy).comp w hy').congr_deriv (by dsimp [dy]; ring)
  have hdx : 0 < dx := by
    have hx : 0 < x := by dsimp [x]; linarith
    exact div_pos (div_pos (sub_pos.mpr (hP.trans (mul_pos hx hS))) (sub_pos.mpr hxy))
      (rootGap_pos (hy.trans hxy))
  have hz := (twoLogEnergy_hasDerivAt hdX hdY).deriv.symm.trans hcrit
  change spectralLog x = (-dy / dx) * spectralLog y
  field_simp
  linarith

/-- Functions along a fixed-mean slice of the jointly analytic critical branch. -/
def branchX (g : (ℝ × ℝ) → ℝ) (e t : ℝ) : ℝ :=
  spectralArgument (highRoot t e (g (t, e)))

def branchY (g : (ℝ × ℝ) → ℝ) (e t : ℝ) : ℝ :=
  spectralArgument (lowRoot t e (g (t, e)))

def branchR (g : (ℝ × ℝ) → ℝ) (e t : ℝ) : ℝ :=
  algebraicRatio t e (g (t, e))

theorem spectralArgument_pos {r : ℝ} (hr : 2 < r) : 0 < spectralArgument r := by
  unfold spectralArgument
  positivity

/-- On the actual analytic minimizing branch and each nearby nonzero mean slice, the
algebraic ratio has nonvanishing t-derivative. Both logarithms are recovered from
logarithmic derivatives of the algebraic arguments and the ratio. -/
theorem minimizing_branch_log_recovery :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8, 0) ∧ g (8, 0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 →
        (∀ w, energy p.1 p.2 (g p) ≤ energy p.1 p.2 w) ∧
        let X := branchX g p.2
        let Y := branchY g p.2
        let R := branchR g p.2
        let t := p.1
        deriv R t ≠ 0 ∧
        Real.log (Y t) = (deriv X t / X t - R t * (deriv Y t / Y t)) / deriv R t ∧
        Real.log (X t) = R t * ((deriv X t / X t - R t * (deriv Y t / Y t)) / deriv R t) := by
  obtain ⟨g, hg, hg0, hmin⟩ := analytic_minimizer
  have ht : ∀ᶠ p : Parameters in 𝓝 (8, 0), 2 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  have hstat : ∀ᶠ p : Parameters in 𝓝 (8, 0), p.2 ≠ 0 →
      Real.log (branchX g p.2 p.1) = branchR g p.2 p.1 * Real.log (branchY g p.2 p.1) := by
    filter_upwards [ht, hmin, eventually_regular] with p ht hm hreg he
    obtain ⟨hy, hy3, hx3⟩ := hreg (g p)
    exact critical_ratio ht he hy (hy3.trans hx3) (((hm he).1 (g p)).mpr rfl)
  obtain ⟨hx, hy⟩ := logs_on_branch_contDiff hg hg0
  have hargs : ∀ᶠ p : Parameters in 𝓝 (8, 0),
      0 < branchX g p.2 p.1 ∧ 0 < branchY g p.2 p.1 ∧ 0 < Real.log (branchY g p.2 p.1) := by
    filter_upwards [eventually_regular] with p hr
    obtain ⟨hyl, hy3, hx3⟩ := hr (g p)
    exact ⟨spectralArgument_pos (hyl.trans (hy3.trans hx3)), spectralArgument_pos hyl, spectralLog_pos hyl⟩
  have hX : ContDiffAt ℝ ω (fun p : Parameters => branchX g p.2 p.1) (8, 0) := by
    apply hx.exp.congr_of_eventuallyEq
    filter_upwards [hargs] with p hp
    exact (Real.exp_log hp.1).symm
  have hY : ContDiffAt ℝ ω (fun p : Parameters => branchY g p.2 p.1) (8, 0) := by
    apply hy.exp.congr_of_eventuallyEq
    filter_upwards [hargs] with p hp
    exact (Real.exp_log hp.2.1).symm
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [hmin, (hstat.and hargs).eventually_nhds, hX.eventually (by simp),
    hY.eventually (by simp), eventually_branchRatio_deriv_ne_zero hg hg0] with p hm hnear hx' hy' hnon he
  have hpath : DifferentiableAt ℝ (fun t : ℝ => (t, p.2)) p.1 := by fun_prop
  have hnear' := hpath.continuousAt.tendsto.eventually hnear
  have hs : (fun t => Real.log (branchX g p.2 t)) =ᶠ[𝓝 p.1]
      (fun t => branchR g p.2 t * Real.log (branchY g p.2 t)) :=
    hnear'.mono (fun _ hh => hh.1 he)
  have hR : (fun t => branchRatio g (t, p.2)) =ᶠ[𝓝 p.1] branchR g p.2 := by
    filter_upwards [hnear'] with t hh
    exact (div_eq_iff hh.2.2.2.ne').mpr (hh.1 he)
  have hDX : DifferentiableAt ℝ (branchX g p.2) p.1 :=
    (hx'.differentiableAt (by simp)).comp (f := fun t : ℝ => (t, p.2)) p.1 hpath
  have hDY : DifferentiableAt ℝ (branchY g p.2) p.1 :=
    (hy'.differentiableAt (by simp)).comp (f := fun t : ℝ => (t, p.2)) p.1 hpath
  obtain ⟨hxp, hyp, hlp⟩ := hnear.self_of_nhds.2
  have hDR : DifferentiableAt ℝ (branchR g p.2) p.1 := by
    apply DifferentiableAt.congr_of_eventuallyEq _ hR.symm
    exact (hDX.log hxp.ne').div (hDY.log hyp.ne') hlp.ne'
  have hn := hR.deriv_eq ▸ hnon
  exact ⟨(hm he).2.1, hn, recover_logs hDX.hasDerivAt hDY.hasDerivAt hDR.hasDerivAt
    hxp.ne' hyp.ne' hn hs⟩

end
end Stationarity
end GaussianEndpoint
