import GaussianEndpoint.Spectra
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

theorem twoLogEnergy_hasDerivAt {x y : ℝ → ℝ} {a dx dy : ℝ}
    (hx : HasDerivAt x dx a) (hy : HasDerivAt y dy a) :
    HasDerivAt (fun z => 2 * (x z ^ 2 + y z ^ 2)) (4 * (x a * dx + y a * dy)) a := by
  apply (((hx.pow 2).add (hy.pow 2)).const_mul 2).congr_deriv
  ring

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

theorem base_critical : deriv (energy 8 0) 0 = 0 := by
  simpa using (baseEnergy_deriv 0).deriv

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

/-- The roots of a quadratic given its sum and product along a smooth path. -/
def plusRoot (S P : ℝ → ℝ) (z : ℝ) := (S z + Real.sqrt (S z ^ 2 - 4*P z))/2
def minusRoot (S P : ℝ → ℝ) (z : ℝ) := (S z - Real.sqrt (S z ^ 2 - 4*P z))/2
def dx (x y s p : ℝ) := (s*x-p)/((x-y)*Real.sqrt (x^2-4))
def dy (x y s p : ℝ) := (p-s*y)/((x-y)*Real.sqrt (y^2-4))

/-- Differentiate the spectral logarithms in terms of the invariant derivatives. -/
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

theorem spectralArgument_pos {r : ℝ} (hr : 2 < r) : 0 < spectralArgument r := by
  unfold spectralArgument
  positivity

end
end Stationarity

theorem witness_sum (t e w : ℝ) :
    spectralSum t 2 e e w = Stationarity.spectralSum t e w := by
  unfold spectralSum spectralSumNumerator Stationarity.spectralSum
  rw [mul_comm t 2]
  ring

theorem witness_product (t e w : ℝ) :
    spectralProduct t 2 e e w = Stationarity.spectralProduct t e w := by
  unfold spectralProduct Stationarity.spectralProduct
  ring

end GaussianEndpoint
