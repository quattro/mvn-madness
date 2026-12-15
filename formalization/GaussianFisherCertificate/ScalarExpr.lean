import GaussianFisherCertificate.ScalarEnergy
import LeanCert.Core.Expr
import Mathlib.Tactic.LinearCombination

namespace GaussianFisherCertificate

open LeanCert.Core (Expr)

private def square (x : Expr) : Expr := .mul x x

private def maxOne (x : Expr) : Expr :=
  .div (.add (.add (.const 1) x) (.sqrt (square (.sub x (.const 1))))) (.const 2)

private def gaugeCenterExpr (s : Expr) : Expr :=
  let t := Expr.mul (.const 10000) (maxOne s)
  .div (.mul (.const 250) (.sub t (.const 1))) (.add t (.const 1))

private def spectralSumExpr (s z : Expr) : Expr :=
  let r := Expr.sqrt (maxOne s)
  let w := Expr.mul (gaugeCenterExpr s) z
  .add (.div (.add (.div (.const 50140001) r) (.mul (.const 135001) r)) (.const 100))
    (.div (.mul (.const 100) (square w)) r)

private def spectralProductExpr (s z : Expr) : Expr :=
  let S := maxOne s
  let w := Expr.mul (gaugeCenterExpr s) (.sub z (.const 1))
  let term1 := Expr.add (.add S (.div (.const 1) (.const 10000))) (.const 10025)
  let term2 := Expr.div (square (.const 5001)) S
  let term3 := Expr.mul (.const 10000) (square (.div (.const 27) (.const 2)))
  let term4 := Expr.div (.const 2500000000) (.add (.mul (.const 10000) S) (.const 1))
  let term5 := Expr.mul (.add (.div (.const 1) S) (.const 10000)) (square w)
  .add (.add (.add (.add term1 term2) term3) term4) term5

private def highRootExpr (sum product : Expr) : Expr :=
  .div (.add sum (.sqrt (.sub (square sum) (.mul (.const 4) product)))) (.const 4)

private def clampedAcoshExpr (x : Expr) : Expr :=
  let y := maxOne x
  .log (.add y (.sqrt (.sub (square y) (.const 1))))

private def energyExpr (sum product : Expr) : Expr :=
  let hi := highRootExpr sum product
  let lo := Expr.div product (.mul (.const 4) hi)
  .mul (.const 2)
    (.add (square (clampedAcoshExpr hi)) (square (clampedAcoshExpr lo)))

def scalarEnergyExpr (s z : Expr) : Expr :=
  energyExpr (spectralSumExpr s z) (spectralProductExpr s z)

private def endpointCenter (s : ℚ) : ℚ := 250 * (10000 * s - 1) / (10000 * s + 1)

private def endpointSum (s : ℚ) (z : Expr) : Expr :=
  .div (.add (.const ((50140001 + 135001 * s) / 100))
    (.mul (.const (100 * (endpointCenter s)^2)) (square z))) (.sqrt (.const s))

private def endpointProduct (s : ℚ) (z : Expr) : Expr :=
  let A₀ := s + 1/10000 + 10025 + 5001^2/s + 10000*(27/2)^2 + 2500000000/(10000*s+1)
  .add (.const A₀) (.mul (.const ((1/s + 10000) * (endpointCenter s)^2))
    (square (.sub z (.const 1))))

/-- Fold constants for a fixed endpoint before interval evaluation. -/
def endpointEnergyExpr (s : ℚ) (z : Expr) : Expr :=
  energyExpr (endpointSum s z) (endpointProduct s z)

section Semantic

variable (ρ : Nat → ℝ)

@[local simp] private theorem eval_const (q : ℚ) :
    Expr.eval ρ (.const q) = (q : ℝ) := rfl
@[local simp] private theorem eval_add (a b : Expr) :
    Expr.eval ρ (.add a b) = Expr.eval ρ a + Expr.eval ρ b := rfl
@[local simp] private theorem eval_sub (a b : Expr) :
    Expr.eval ρ (.sub a b) = Expr.eval ρ a - Expr.eval ρ b := rfl
@[local simp] private theorem eval_mul (a b : Expr) :
    Expr.eval ρ (.mul a b) = Expr.eval ρ a * Expr.eval ρ b := rfl
@[local simp] private theorem eval_div (a b : Expr) :
    Expr.eval ρ (.div a b) = Expr.eval ρ a / Expr.eval ρ b := rfl
@[local simp] private theorem eval_square (a : Expr) :
    Expr.eval ρ (square a) = (Expr.eval ρ a)^2 := by
  simp [square, pow_two]
@[local simp] private theorem eval_sqrt (a : Expr) :
    Expr.eval ρ (.sqrt a) = Real.sqrt (Expr.eval ρ a) := rfl
@[local simp] private theorem eval_log (a : Expr) :
    Expr.eval ρ (.log a) = Real.log (Expr.eval ρ a) := rfl

@[local simp] private theorem eval_maxOne (x : Expr) :
    Expr.eval ρ (maxOne x) = max 1 (Expr.eval ρ x) := by
  simp only [maxOne, eval_div, eval_sqrt, eval_square, eval_sub, eval_add, eval_const,
    Rat.cast_one, Rat.cast_ofNat, Real.sqrt_sq_eq_abs]
  by_cases h : 1 ≤ Expr.eval ρ x
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h]
    ring
  · have h' := (lt_of_not_ge h).le
    rw [abs_of_nonpos (sub_nonpos.mpr h'), max_eq_left h']
    ring

@[local simp] private theorem eval_gaugeCenterExpr (s : Expr) :
    Expr.eval ρ (gaugeCenterExpr s) = gaugeCenter (Expr.eval ρ s) := by
  simp [gaugeCenterExpr, gaugeCenter, positiveScale]

@[local simp] private theorem eval_spectralSumExpr (s z : Expr) :
    Expr.eval ρ (spectralSumExpr s z) = spectralSum (Expr.eval ρ s) (Expr.eval ρ z) := by
  simp [spectralSumExpr, spectralSum, positiveScale]

@[local simp] private theorem eval_spectralProductExpr (s z : Expr) :
    Expr.eval ρ (spectralProductExpr s z) = spectralProduct (Expr.eval ρ s) (Expr.eval ρ z) := by
  simp [spectralProductExpr, spectralProduct, positiveScale]

@[local simp] private theorem eval_clampedAcoshExpr (x : Expr) :
    Expr.eval ρ (clampedAcoshExpr x) = clampedAcosh (Expr.eval ρ x) := by
  simp [clampedAcoshExpr, clampedAcosh]

theorem eval_scalarEnergyExpr (s z : Expr) :
    Expr.eval ρ (scalarEnergyExpr s z) = scalarEnergy (Expr.eval ρ s) (Expr.eval ρ z) := by
  simp [scalarEnergyExpr, energyExpr, highRootExpr, scalarEnergy, highRoot, lowRoot]

private theorem endpointCenter_cast (s : ℚ) (hs : (1 : ℝ) ≤ s) :
    (endpointCenter s : ℝ) = gaugeCenter s := by
  simp [endpointCenter, gaugeCenter, positiveScale, max_eq_right hs]

private theorem eval_endpointSum (s : ℚ) (hs : (1 : ℝ) ≤ s) (z : Expr) :
    Expr.eval ρ (endpointSum s z) = spectralSum s (Expr.eval ρ z) := by
  simp only [endpointSum, spectralSum, positiveScale, max_eq_right hs, eval_div, eval_sqrt,
    eval_add, eval_mul, eval_square, eval_const, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_pow, endpointCenter_cast s hs]
  have hp : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
  have hr : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp [hr]
  linear_combination -135001 * (Real.sq_sqrt hp.le)

private theorem eval_endpointProduct (s : ℚ) (hs : (1 : ℝ) ≤ s) (z : Expr) :
    Expr.eval ρ (endpointProduct s z) = spectralProduct s (Expr.eval ρ z) := by
  simp only [endpointProduct, spectralProduct, positiveScale, max_eq_right hs,
    eval_sub, eval_add, eval_mul, eval_square, eval_const, Rat.cast_div, Rat.cast_add,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_pow, endpointCenter_cast s hs]
  ring

theorem eval_endpointEnergyExpr (s : ℚ) (hs : (1 : ℝ) ≤ s) (z : Expr) :
    Expr.eval ρ (endpointEnergyExpr s z) = scalarEnergy s (Expr.eval ρ z) := by
  simp [endpointEnergyExpr, energyExpr, highRootExpr, scalarEnergy, highRoot, lowRoot,
    eval_endpointSum ρ s hs, eval_endpointProduct ρ s hs]

end Semantic

end GaussianFisherCertificate

#print axioms GaussianFisherCertificate.eval_scalarEnergyExpr
