import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.Ring

/-! Function-field consequences of the two quadratic spectral invariants. -/

namespace GaussianEndpoint
open Polynomial

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- A nonzero linear coefficient certifies that this quadratic relation is nontrivial,
even where the leading coefficient vanishes. -/
private theorem algebraic_of_linear_coefficient (d₂ d₁ d₀ : k) (w : E) (hd : d₁ ≠ 0)
    (h : algebraMap k E d₂ * w^2 + algebraMap k E d₁ * w + algebraMap k E d₀ = 0) :
    IsAlgebraic k w := by
  let p : k[X] := C d₂ * X^2 + C d₁ * X + C d₀
  refine ⟨p, ?_, ?_⟩
  · intro hp
    have hc := congrArg (fun q : k[X] => q.coeff 1) hp
    simp [p, coeff_C_mul, coeff_X_pow, coeff_C, hd] at hc
  · simpa [p, aeval_def] using h

/-- If the fiber parameter is transcendental, so is either spectral root.
The coefficient of `w` in the spectral equation is the nonzero `p₁`. -/
theorem spectralRoot_transcendental (s₀ s₂ p₀ p₁ p₂ : k) (w z : E)
    (hp : p₁ ≠ 0) (hw : Transcendental k w)
    (hz : z^2 - (algebraMap k E s₀ + algebraMap k E s₂ * w^2)*z +
      (algebraMap k E p₀ + algebraMap k E p₁*w + algebraMap k E p₂*w^2) = 0) :
    Transcendental k z := by
  intro hzalg
  let A := algebraicClosure k E
  let z' : A := ⟨z, mem_algebraicClosure_iff.2 hzalg⟩
  let f := algebraMap k A
  apply hw.algebraicClosure
  apply algebraic_of_linear_coefficient (f p₂ - f s₂ * z') (f p₁)
    (z'^2 - f s₀*z' + f p₀) w ((map_ne_zero f).2 hp)
  simpa [f, z', A, ← IsScalarTower.algebraMap_apply] using
    (show (algebraMap k E p₂ - algebraMap k E s₂ * z) * w^2 +
        algebraMap k E p₁*w + (z^2 - algebraMap k E s₀*z + algebraMap k E p₀) = 0 by
      linear_combination hz)

/-- The corresponding reciprocal spectral argument is also nonconstant over the base. -/
theorem reciprocalArgument_transcendental (U : E)
    (hz : Transcendental k (U + U⁻¹)) : Transcendental k U := by
  intro h
  apply hz
  rw [← mem_algebraicClosure_iff] at h ⊢
  exact add_mem h (inv_mem h)

/-- The sum of the spectral roots recovers the fiber coordinate algebraically. -/
theorem algebraic_of_spectralSum (s₀ s₂ x y : k) (w : E) (hs : s₂ ≠ 0)
    (h : algebraMap k E (x+y) = algebraMap k E s₀ + algebraMap k E s₂*w^2) :
    IsAlgebraic k w := by
  let p : k[X] := C s₂ * X^2 + C (s₀-(x+y))
  refine ⟨p, ?_, ?_⟩
  · intro hp
    have hc := congrArg (fun q : k[X] => q.coeff 2) hp
    simp [p, coeff_C_mul, coeff_X_pow, hs] at hc
  · simp [p]
    rw [map_add] at h
    linear_combination -h

end GaussianEndpoint
