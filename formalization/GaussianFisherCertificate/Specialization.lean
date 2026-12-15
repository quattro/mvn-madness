import GaussianFisherCertificate.ScalarEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GaussianFisherCertificate

/-- The completed-square invariant equals the general polynomial invariant
at the certificate's fixed mean and second precision. -/
theorem spectralProduct_specialization (s z : ℝ) (hs : 1 ≤ s) :
    let a : ℝ := 1 / s
    let b : ℝ := 10000
    let u : ℝ := 100
    let v : ℝ := 5
    let w := gaugeCenter s * z
    let A₀ := a + b + 1 / a + 1 / b + (a + 1) * u^2 + (b + 1) * v^2 +
      (a * u^2 + b * v^2) * (u^2 + v^2) / 4
    spectralProduct s z = A₀ + (a + b) * w^2 + (a - b) * u * v * w := by
  have hpos := lt_of_lt_of_le zero_lt_one hs
  have hden : 10000 * s + 1 ≠ 0 := by positivity
  simp only [spectralProduct, gaugeCenter, positiveScale, max_eq_right hs]
  field_simp [hpos.ne', hden]
  ring

/-- The specialized sum invariant uses the same positive square root
as the general invariant. -/
theorem spectralSum_specialization (s z : ℝ) (hs : 1 ≤ s) :
    let a : ℝ := 1 / s
    let b : ℝ := 10000
    let u : ℝ := 100
    let v : ℝ := 5
    let w := gaugeCenter s * z
    let k := Real.sqrt (a * b)
    let T₀ := ((a + 1) * (b + 1) + (a * (b + 1) * u^2 + b * (a + 1) * v^2) / 2) / k
    spectralSum s z = T₀ + k * w^2 := by
  have hpos := lt_of_lt_of_le zero_lt_one hs
  have hk : Real.sqrt ((1 / s : ℝ) * 10000) = 100 / Real.sqrt s := by
    rw [show (1 / s : ℝ) * 10000 = 10000 / s by ring, Real.sqrt_div (by norm_num)]
    rw [show (10000 : ℝ) = (100 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
  simp only [spectralSum, gaugeCenter, positiveScale, max_eq_right hs, hk]
  generalize hr : Real.sqrt s = r
  have hrpos : 0 < r := hr ▸ Real.sqrt_pos.2 hpos
  have hrsq : r^2 = s := hr ▸ Real.sq_sqrt hpos.le
  rw [← hrsq]
  have hden : 10000 * r^2 + 1 ≠ 0 := by positivity
  field_simp [hrpos.ne', hden]
  ring

#print axioms spectralProduct_specialization
#print axioms spectralSum_specialization

end GaussianFisherCertificate
