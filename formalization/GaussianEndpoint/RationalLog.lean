import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Logarithmic derivatives of rational functions vanish at infinity.
Mathlib sets the integer degree of zero to zero, so properness includes
zero as a separate case. -/

namespace GaussianEndpoint.RationalLog

open Polynomial

variable {k : Type*} [Field k]

private noncomputable abbrev embed := algebraMap k[X] (RatFunc k)

private noncomputable def quotientRule (p q : k[X]) : RatFunc k :=
  (embed p.derivative * embed q - embed p * embed q.derivative) / (embed q)^2

/-- The quotient rule descends to rational functions because a common
nonzero polynomial factor cancels with its derivative. -/
noncomputable def differentiate (f : RatFunc k) : RatFunc k :=
  f.liftOn' quotientRule fun {p q a} hq ha ↦ by
    have hq' := RatFunc.algebraMap_ne_zero hq
    have ha' := RatFunc.algebraMap_ne_zero ha
    simp only [quotientRule, derivative_mul, map_mul, map_add, embed]
    field_simp
    ring

theorem differentiate_div (p q : k[X]) :
    differentiate (embed p / embed q) = quotientRule p q := by
  apply RatFunc.liftOn'_div
  intro z
  simp [quotientRule]

theorem differentiate_poly (p : k[X]) : differentiate (embed p) = embed p.derivative := by
  have h := differentiate_div p 1
  simpa [quotientRule] using h

private theorem differentiate_add (f g : RatFunc k) :
    differentiate (f+g) = differentiate f + differentiate g := by
  induction f using RatFunc.induction_on with | f p q hq
  induction g using RatFunc.induction_on with | f r s hs
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hs' := RatFunc.algebraMap_ne_zero hs
  have hsum : embed p / embed q + embed r / embed s =
      embed (p*s+q*r) / embed (q*s) := by
    simp only [map_add, map_mul]
    field_simp
  rw [hsum, differentiate_div, differentiate_div, differentiate_div]
  simp only [quotientRule, derivative_mul, map_add, map_mul, embed]
  field_simp
  ring

private theorem differentiate_mul (f g : RatFunc k) :
    differentiate (f*g) = f*differentiate g + g*differentiate f := by
  induction f using RatFunc.induction_on with | f p q hq
  induction g using RatFunc.induction_on with | f r s hs
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hs' := RatFunc.algebraMap_ne_zero hs
  have hmul : embed p / embed q * (embed r / embed s) =
      embed (p*r) / embed (q*s) := by rw [div_mul_div_comm, map_mul, map_mul]
  rw [hmul, differentiate_div, differentiate_div, differentiate_div]
  simp only [quotientRule, derivative_mul, map_add, map_mul, embed]
  field_simp
  ring

/-- The k-derivation d/dX on k(X). -/
noncomputable def derivation (k : Type*) [Field k] : Derivation k (RatFunc k) (RatFunc k) where
  toFun := differentiate
  map_add' := differentiate_add
  map_smul' := by
    intro a x
    rw [RatFunc.smul_eq_C_mul, differentiate_mul, ← RatFunc.algebraMap_C, differentiate_poly]
    simp [RatFunc.smul_eq_C_mul]
  leibniz' := differentiate_mul
  map_one_eq_zero' := by simpa using differentiate_poly (1 : k[X])

theorem derivation_X : derivation k RatFunc.X = 1 := by
  simpa [derivation] using differentiate_poly (Polynomial.X : k[X])

/-- The functions which vanish at infinity are a k-vector subspace. -/
noncomputable def properAtInfinity (k : Type*) [Field k] : Submodule k (RatFunc k) where
  carrier := {x | x = 0 ∨ x.intDegree < 0}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · simp
    · simpa using Or.inr hy
    · simpa using Or.inr hx
    · by_cases h : x+y=0
      · exact Or.inl h
      · exact Or.inr <| (RatFunc.intDegree_add_le h).trans_lt (max_lt hx hy)
  smul_mem' := by
    rintro a x (rfl | hx)
    · simp
    · by_cases ha : a = 0
      · simp [ha]
      · by_cases hz : x = 0
        · simp [hz]
        · right
          rw [RatFunc.smul_eq_C_mul, RatFunc.intDegree_mul ((_root_.map_ne_zero RatFunc.C).mpr ha) hz,
            RatFunc.intDegree_C, zero_add]
          exact hx

theorem polynomial_logDerivative_proper (p : k[X]) :
    embed p.derivative / embed p ∈ properAtInfinity k := by
  by_cases hd : p.derivative = 0
  · simp [hd]
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  right
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hd) (RatFunc.algebraMap_ne_zero hp),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  have hl := natDegree_derivative_lt (fun hz ↦ hd (derivative_of_natDegree_zero hz))
  omega

/-- The logarithmic derivative has integer degree at most -1 unless it
vanishes. The proof works over every field. -/
theorem logDerivative_proper (f : RatFunc k) :
    derivation k f / f ∈ properAtInfinity k := by
  induction f using RatFunc.induction_on with | f p q hq
  by_cases hp : p = 0
  · simp [hp]
  have hp' := RatFunc.algebraMap_ne_zero hp
  have hq' := RatFunc.algebraMap_ne_zero hq
  have he : derivation k (embed p / embed q) / (embed p / embed q) =
      embed p.derivative / embed p - embed q.derivative / embed q := by
    change differentiate _ / _ = _
    rw [differentiate_div, quotientRule]
    field_simp
  rw [he]
  exact (properAtInfinity k).sub_mem (polynomial_logDerivative_proper p)
    (polynomial_logDerivative_proper q)

/-- A finite linear combination of logarithmic derivatives cannot be a
nonzero constant. -/
theorem log_sum_eq_constant {ι : Type*} (s : Finset ι) (c : ι → k)
    (f : ι → RatFunc k) (a : k)
    (he : ∑ i ∈ s, c i • (derivation k (f i) / f i) = RatFunc.C a) : a = 0 := by
  have h : (∑ i ∈ s, c i • (derivation k (f i) / f i)) ∈ properAtInfinity k :=
    (properAtInfinity k).sum_mem fun i _ ↦
      (properAtInfinity k).smul_mem _ (logDerivative_proper (f i))
  rw [he] at h
  rcases h with h | h
  · exact (map_eq_zero RatFunc.C).mp h
  · simp at h

end GaussianEndpoint.RationalLog
