import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Relrank
import Mathlib.Algebra.Polynomial.Derivative

/-! The field-degree obstruction at the last step of the inverse-primitive argument. -/
namespace GaussianEndpoint
open Polynomial IntermediateField
open scoped IntermediateField

variable {k : Type*} [Field k] [CharZero k]

/-- If a polynomial has degree at least two then its derivative is not a rational
function of that polynomial. The degrees of the two intermediate fields would
force the degree of the polynomial to divide its predecessor. -/
theorem derivative_not_mem_polynomial_field (p : k[X]) (hp : 2 ≤ p.natDegree) :
    algebraMap k[X] (RatFunc k) p.derivative ∉ k⟮algebraMap k[X] (RatFunc k) p⟯ := by
  intro h
  have hle := adjoin_simple_le_iff.mpr h
  have hmul := relfinrank_mul_finrank_top hle
  have ranks (q : k[X]) :
      Module.finrank k⟮algebraMap k[X] (RatFunc k) q⟯ (RatFunc k) = q.natDegree := by
    rw [RatFunc.finrank_eq_max_natDegree]
    simp
  rw [ranks, ranks, natDegree_derivative] at hmul
  have hd : p.natDegree ∣ p.natDegree - 1 :=
    ⟨_, hmul.symm.trans (Nat.mul_comm _ _)⟩
  have := Nat.le_of_dvd (by omega : 0 < p.natDegree - 1) hd
  omega

end GaussianEndpoint
