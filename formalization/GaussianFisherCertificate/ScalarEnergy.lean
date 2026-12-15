import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace GaussianFisherCertificate

noncomputable section

/-- The fixed normalized family has mean (100, 5) and covariance diag(s, 1/10000). -/
def positiveScale (s : ℝ) : ℝ := max 1 s

/-- Normalize the gauge to ω = m(s) z, with m(s) the vertex of the product invariant. -/
def gaugeCenter (s : ℝ) : ℝ :=
  250 * (10000 * positiveScale s - 1) / (10000 * positiveScale s + 1)

/-- Sum of the two rescaled spectral parameters, with the common square root simplified. -/
def spectralSum (s z : ℝ) : ℝ :=
  let r := Real.sqrt (positiveScale s)
  (50140001 / r + 135001 * r) / 100 + 100 * (gaugeCenter s * z)^2 / r

/-- Product of the two rescaled spectral parameters, in completed-square form. -/
def spectralProduct (s z : ℝ) : ℝ :=
  let S := positiveScale s
  S + 1/10000 + 10025 + 5001^2/S + 10000*(27/2)^2 + 2500000000/(10000*S+1) +
    (1/S + 10000) * (gaugeCenter s * (z - 1))^2

def highRoot (s z : ℝ) : ℝ :=
  (spectralSum s z + Real.sqrt ((spectralSum s z)^2 - 4 * spectralProduct s z)) / 4

def lowRoot (s z : ℝ) : ℝ :=
  spectralProduct s z / (4 * highRoot s z)

/-- Extend acosh continuously below one for the scalar problem. -/
def clampedAcosh (x : ℝ) : ℝ :=
  let y := max 1 x
  Real.log (y + Real.sqrt (y^2 - 1))

def scalarEnergy (s z : ℝ) : ℝ :=
  2 * ((clampedAcosh (highRoot s z))^2 + (clampedAcosh (lowRoot s z))^2)

private theorem positiveScale_pos (s : ℝ) : 0 < positiveScale s :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 s)

private theorem scaleRoot_pos (s : ℝ) : 0 < Real.sqrt (positiveScale s) :=
  Real.sqrt_pos.2 (positiveScale_pos s)

private theorem spectralSum_pos (s z : ℝ) : 0 < spectralSum s z := by
  have h := scaleRoot_pos s
  unfold spectralSum
  positivity

private theorem highRoot_pos (s z : ℝ) : 0 < highRoot s z := by
  have h := spectralSum_pos s z
  unfold highRoot
  positivity

theorem continuous_scalarEnergy : Continuous (Function.uncurry scalarEnergy) := by
  have scale : Continuous positiveScale := continuous_const.max continuous_id
  have center : Continuous gaugeCenter := by
    unfold gaugeCenter
    have hn (s : ℝ) : 10000 * positiveScale s + 1 ≠ 0 := by
      have h := positiveScale_pos s
      positivity
    fun_prop (disch := first | exact hn _ | intro s; exact hn s)
  let S (p : ℝ × ℝ) := positiveScale p.1
  let r (p : ℝ × ℝ) := Real.sqrt (S p)
  have hS : Continuous S := scale.comp continuous_fst
  have hr : Continuous r := Real.continuous_sqrt.comp hS
  have hrne (p : ℝ × ℝ) : r p ≠ 0 := (scaleRoot_pos p.1).ne'
  have hsne (p : ℝ × ℝ) : S p ≠ 0 := (positiveScale_pos p.1).ne'
  have hg : Continuous (fun p : ℝ × ℝ => gaugeCenter p.1) := center.comp continuous_fst
  have hsum : Continuous (Function.uncurry spectralSum) := by
    change Continuous (fun p : ℝ × ℝ =>
      (50140001 / r p + 135001 * r p) / 100 +
      100 * (gaugeCenter p.1 * p.2)^2 / r p)
    exact (((continuous_const.div hr hrne).add
      (continuous_const.mul hr)).div_const 100).add
      ((continuous_const.mul ((hg.mul continuous_snd).pow 2)).div hr hrne)
  have hprod : Continuous (Function.uncurry spectralProduct) := by
    change Continuous (fun p : ℝ × ℝ => S p + 1/10000 + 10025 + 5001^2/S p +
      10000*(27/2)^2 + 2500000000/(10000*S p+1) +
      (1/S p + 10000) * (gaugeCenter p.1 * (p.2 - 1))^2)
    have hden (p : ℝ × ℝ) : 10000 * S p + 1 ≠ 0 := by
      have h : 0 < S p := positiveScale_pos p.1
      positivity
    exact (((((hS.add continuous_const).add continuous_const).add
      (continuous_const.div hS hsne)).add continuous_const).add
      (continuous_const.div ((continuous_const.mul hS).add continuous_const) hden)).add
      (((continuous_const.div hS hsne).add continuous_const).mul
        ((hg.mul (continuous_snd.sub continuous_const)).pow 2))
  have hi : Continuous (Function.uncurry highRoot) := by
    change Continuous (fun p : ℝ × ℝ =>
      (Function.uncurry spectralSum p +
        Real.sqrt ((Function.uncurry spectralSum p)^2 -
          4 * Function.uncurry spectralProduct p)) / 4)
    fun_prop
  have low : Continuous (Function.uncurry lowRoot) := by
    change Continuous (fun p : ℝ × ℝ =>
      Function.uncurry spectralProduct p / (4 * Function.uncurry highRoot p))
    exact hprod.div (continuous_const.mul hi) (fun p =>
      mul_ne_zero (by norm_num) (highRoot_pos p.1 p.2).ne')
  have hacosh : Continuous clampedAcosh := by
    unfold clampedAcosh
    apply Continuous.log
    · fun_prop
    · intro x
      have : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left 1 x)
      positivity
  change Continuous (fun p : ℝ × ℝ =>
    2 * ((clampedAcosh (Function.uncurry highRoot p))^2 +
      (clampedAcosh (Function.uncurry lowRoot p))^2))
  fun_prop

end

end GaussianFisherCertificate
