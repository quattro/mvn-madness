import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! The two roots of the quadratic spectral equation are conjugate over the
rational function field in the fiber coordinate. We exclude a rational root by
integral closedness and the degrees of its trace and norm. -/

namespace GaussianEndpoint
open Polynomial

variable {k : Type*} [Field k]

private theorem no_polynomial_pair (S P : k[X]) (hs : S.natDegree = 2)
    (hp : P.natDegree ≤ 2) (hs₁ : S.coeff 1 = 0) (hp₁ : P.coeff 1 ≠ 0) :
    ¬ ∃ x y : k[X], x+y=S ∧ x*y=P := by
  rintro ⟨x, y, rfl, rfl⟩
  have hn : x*y ≠ 0 := fun h => hp₁ (by rw [h]; simp)
  have hdeg := natDegree_add_le x y
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hp
  have hc (a b : k[X]) (ha : a.natDegree = 0) (h : (a+b).coeff 1 = 0) :
      (a*b).coeff 1 = 0 := by
    rw [eq_C_of_natDegree_eq_zero ha] at h ⊢
    simp at h
    rw [coeff_C_mul, h, mul_zero]
  rcases (show x.natDegree = 0 ∨ y.natDegree = 0 by omega) with hx | hy
  · exact hp₁ (hc x y hx hs₁)
  · exact hp₁ (by simpa [mul_comm] using hc y x hy (by simpa [add_comm] using hs₁))

/-- Over k(w), the manuscript's quadratic spectral polynomial has no root
when its sum has a nonzero quadratic coefficient and its product has a
nonzero linear coefficient. -/
theorem spectralPolynomial_no_rational_root (s₀ s₂ p₀ p₁ p₂ : k) (hs : s₂ ≠ 0)
    (hp : p₁ ≠ 0) :
    let S : k[X] := C s₂ * X^2 + C s₀
    let P : k[X] := C p₂ * X^2 + C p₁ * X + C p₀
    let f := algebraMap k[X] (RatFunc k)
    ¬ ∃ z : RatFunc k, z^2 - f S*z + f P = 0 := by
  intro S P f
  rintro ⟨z, hz⟩
  let m : Polynomial k[X] := X^2 - C S * X + C P
  have hi : IsIntegral k[X] z := by
    refine ⟨m, ?_, ?_⟩
    · dsimp only [m]; monicity!
    · simpa [m, f] using hz
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hpoly : x^2-S*x+P = 0 := by
    apply (IsFractionRing.injective k[X] (RatFunc k))
    simpa [f] using hz
  apply no_polynomial_pair S P
  · dsimp only [S]
    compute_degree!
  · dsimp only [P]; compute_degree!
  · simp [S, coeff_C_mul]
  · simpa [P, coeff_C_mul] using hp
  · exact ⟨x, S-x, by ring, by linear_combination -hpoly⟩

end GaussianEndpoint
