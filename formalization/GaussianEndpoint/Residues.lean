import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Two residue tests for horizontal differentials

For a differential field extension `K/k`, a relative form is horizontal when
its pairing with each relative derivation differentiates by the commutator.
This dual description uses the universal property of Kähler differentials.
In particular it works when the total derivative acts nontrivially on `k`.

Two residue functionals whose values on `dX/X, dY/Y` have nonzero determinant
obstruct dimension one if `X, Y` have logarithmic primitives in `K`.
A local Laurent expansion supplies each residue functional. The final result
requires two such expansions with independent vectors of integer orders.
-/

namespace GaussianEndpoint

noncomputable section

open HahnSeries

section Laurent

variable {E k K : Type*} [Field E] [Field k] [Field K] [Algebra k K]

private def eulerLinear (E : Type*) [Field E] : E⟦ℤ⟧ →ₗ[E] E⟦ℤ⟧ where
  toFun f := {
    coeff := fun n => (n : E) * f.coeff n
    isPWO_support' := f.isPWO_support.mono fun n hn h => hn (by simp [h]) }
  map_add' f g := by ext n; simp [coeff_add, mul_add]
  map_smul' r f := by ext n; simp [coeff_smul, smul_eq_mul, mul_left_comm]

private theorem euler_support (f : E⟦ℤ⟧) : (eulerLinear E f).support ⊆ f.support :=
  fun n hn h => hn (show (n : E) * f.coeff n = 0 by rw [h, mul_zero])

/-- The Euler derivation `q d/dq` on a Laurent field multiplies coefficient
`n` by `n`. Its Leibniz rule follows from addition of exponents in a product. -/
def laurentEuler (E : Type*) [Field E] : Derivation E E⟦ℤ⟧ E⟦ℤ⟧ :=
  Derivation.mk' (eulerLinear E) fun f g => by
    change eulerLinear E (f * g) = f * eulerLinear E g + g * eulerLinear E f
    rw [mul_comm g, add_comm]
    ext n
    change (n : E) * (f * g).coeff n = _
    rw [coeff_add, coeff_mul_left' f.isPWO_support (euler_support f),
      coeff_mul_right' g.isPWO_support (euler_support g), coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := (Finset.mem_antidiagonal.mp hij).2.2
    change (n : E) * (f.coeff ij.1 * g.coeff ij.2) =
      (ij.1 : E) * f.coeff ij.1 * g.coeff ij.2 + f.coeff ij.1 * ((ij.2 : E) * g.coeff ij.2)
    rw [← hs, Int.cast_add]
    ring

theorem laurentEuler_coeff (f : E⟦ℤ⟧) (n : ℤ) :
    (laurentEuler E f).coeff n = (n : E) * f.coeff n := rfl

/-- In the trivialization `dq/q`, residue is the constant coefficient. -/
theorem laurent_exact_residue (f : E⟦ℤ⟧) : (laurentEuler E f).coeff 0 = 0 := by
  simp [laurentEuler_coeff]

/-- The residue of `df/f` is the integer order of the Laurent expansion. -/
theorem laurent_log_residue (f : E⟦ℤ⟧) (hf : f ≠ 0) :
    ((laurentEuler E f) * f⁻¹).coeff 0 = (f.order : E) := by
  let remainder := laurentEuler E f - (f.order : E) • f
  have hzero : (remainder * f⁻¹).coeff 0 = 0 := by
    by_cases hr : remainder = 0
    · simp [hr]
    have horder : f.order + 1 ≤ remainder.order := by
      apply (le_order_iff_forall hr).2
      intro n hn
      change (laurentEuler E f - (f.order : E) • f).coeff n = 0
      rw [coeff_sub, laurentEuler_coeff, coeff_smul, smul_eq_mul]
      rcases eq_or_lt_of_le (show n ≤ f.order by omega) with heq | hlt
      · simp [heq]
      · simp [coeff_eq_zero_of_lt_order hlt]
    have hinv : f.order + f⁻¹.order = 0 := by
      rw [← order_mul hf (inv_ne_zero hf), mul_inv_cancel₀ hf, order_one]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul hr (inv_ne_zero hf)]
    omega
  rw [show remainder = laurentEuler E f - (f.order : E) • f from rfl,
    sub_mul, smul_mul_assoc, mul_inv_cancel₀ hf, coeff_sub, coeff_smul] at hzero
  simpa using sub_eq_zero.mp hzero

variable [Algebra k E]

/-- The residue on relative differentials induced by a local expansion in `E((q))`. -/
def residueAtExpansion (φ : K →ₐ[k] E⟦ℤ⟧) : Ω[K⁄k] →ₗ[k] E :=
  letI := φ.toRingHom.toAlgebra
  let δ := ((laurentEuler E).restrictScalars k).compAlgebraMap K
  (HahnSeries.coeff.linearMap 0).comp (δ.liftKaehlerDifferential.restrictScalars k)

theorem residueAtExpansion_smul_D (φ : K →ₐ[k] E⟦ℤ⟧) (a b : K) :
    residueAtExpansion φ (a • KaehlerDifferential.D k K b) =
      (φ a * laurentEuler E (φ b)).coeff 0 := by
  let := φ.toRingHom.toAlgebra
  let δ := ((laurentEuler E).restrictScalars k).compAlgebraMap K
  change (δ.liftKaehlerDifferential (a • KaehlerDifferential.D k K b)).coeff 0 = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem residueAtExpansion_D (φ : K →ₐ[k] E⟦ℤ⟧) (b : K) :
    residueAtExpansion φ (KaehlerDifferential.D k K b) = 0 := by
  simpa [laurent_exact_residue] using residueAtExpansion_smul_D φ 1 b

theorem residueAtExpansion_log (φ : K →ₐ[k] E⟦ℤ⟧) (b : K) (hb : b ≠ 0) :
    residueAtExpansion φ (b⁻¹ • KaehlerDifferential.D k K b) = ((φ b).order : E) := by
  rw [residueAtExpansion_smul_D, map_inv₀, mul_comm, laurent_log_residue]
  exact (map_ne_zero φ).2 hb


end Laurent

open scoped Differential

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The relative logarithmic differential of a field element. -/
def logDifferential (k : Type*) [Field k] [Algebra k K] (u : K) : Ω[K⁄k] :=
  u⁻¹ • KaehlerDifferential.D k K u

/-- The form associated to a candidate logarithmic primitive. -/
def logDifference (k : Type*) [Field k] [Algebra k K] (l u : K) : Ω[K⁄k] :=
  KaehlerDifferential.D k K l - logDifferential k u

variable [Differential k] [Differential K] [DifferentialAlgebra k K]

/-- Commuting the total derivative with a relative derivation gives another
relative derivation, since the total derivative preserves the base field. -/
def relativeCommutator (δ : Derivation k K K) : Derivation k K K where
  toFun x := (δ x)′ - δ x′
  map_add' x y := by simp only [map_add]; abel
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.smul_def r]
    simp only [Derivation.leibniz, Derivation.map_algebraMap,
      deriv_algebraMap, smul_eq_mul, map_add, mul_zero, add_zero]
    ring
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (δ (x * y))′ - δ (x * y)′ =
      x * ((δ y)′ - δ y′) + y * ((δ x)′ - δ x′)
    simp only [Derivation.leibniz, map_add, smul_eq_mul]
    ring

/-- A form is horizontal if differentiation of its evaluation on a tangent
derivation is evaluation on the commutator with the total derivative. -/
def IsHorizontal (ω : Ω[K⁄k]) : Prop :=
  ∀ f : Ω[K⁄k] →ₗ[K] K, (f ω)′ =
    (relativeCommutator (f.compDer (KaehlerDifferential.D k K))).liftKaehlerDifferential ω

/-- The differential equation for a logarithmic primitive makes its relative
logarithmic difference horizontal. -/
theorem isHorizontal_logDifference (l u : K) (h : l′ = u′ / u) :
    IsHorizontal (logDifference k l u) := by
  intro f
  let δ := f.compDer (KaehlerDifferential.D k K)
  simp only [logDifference, logDifferential, map_sub, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
  change (δ l)′ - (u⁻¹ * δ u)′ = (δ l)′ - δ l′ - u⁻¹ * ((δ u)′ - δ u′)
  simp only [h, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv,
    smul_eq_mul]
  ring

/-- For two horizontal forms, independence over a subfield containing all total
constants implies independence over the full differential field. -/
theorem linearIndependent_horizontal_pair [Differential.ContainConstants k K]
    {x y : Ω[K⁄k]} (hx : IsHorizontal x) (hy : IsHorizontal y)
    (h : LinearIndependent k ![x, y]) : LinearIndependent K ![x, y] := by
  have x_ne : x ≠ 0 := by simpa using h.ne_zero (0 : Fin 2)
  apply (LinearIndependent.pair_iff' x_ne).2
  intro a ha
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K x_ne
  have fy : f y = a := by rw [← ha, map_smul, hf, smul_eq_mul, mul_one]
  have da := hy f
  rw [fy, ← ha, map_smul, ← hx f, hf, Derivation.map_one_eq_zero, smul_zero] at da
  obtain ⟨r, hr⟩ := mem_range_of_deriv_eq_zero k da
  apply (LinearIndependent.pair_iff' x_ne).1 h r
  rw [← ha, ← hr, algebraMap_smul]

section Residues

variable {E : Type*} [Field E] [Algebra k E]

omit [Differential k] in
/-- Two scalar-valued tests detect independence if their evaluation matrix has
nonzero determinant. Their linearity is only required over the base field. -/
theorem linearIndependent_of_two_tests {M : Type*} [AddCommGroup M] [Module k M]
    (P Q : M →ₗ[k] E) {x y : M} (det : P x * Q y ≠ P y * Q x) :
    LinearIndependent k ![x, y] := by
  have x_ne : x ≠ 0 := by
    rintro rfl
    simp at det
  apply (LinearIndependent.pair_iff' x_ne).2
  rintro a rfl
  apply det
  simp only [map_smul, Algebra.smul_def]
  ring

/-- On a curve, residues annihilate exact forms and give the orders on
logarithmic differentials. Independent order vectors therefore obstruct a
single relative differential dimension. -/
theorem two_le_finrank_of_logarithmic_residues [Differential.ContainConstants k K]
    [FiniteDimensional K Ω[K⁄k]] (P Q : Ω[K⁄k] →ₗ[k] E)
    (exactP : ∀ z, P (KaehlerDifferential.D k K z) = 0)
    (exactQ : ∀ z, Q (KaehlerDifferential.D k K z) = 0)
    (lX X lY Y : K) (hX : lX′ = X′ / X) (hY : lY′ = Y′ / Y)
    (det : P (logDifferential k X) * Q (logDifferential k Y) ≠
      P (logDifferential k Y) * Q (logDifferential k X)) :
    2 ≤ Module.finrank K Ω[K⁄k] := by
  have h := linearIndependent_horizontal_pair
    (isHorizontal_logDifference (k := k) lX X hX)
    (isHorizontal_logDifference (k := k) lY Y hY)
    (linearIndependent_of_two_tests P Q (by simpa [logDifference, exactP, exactQ] using det))
  simpa using h.fintype_card_le_finrank

/-- The one-variable obstruction with geometric inputs expressed as two local
Laurent expansions. The integer determinant may be computed before extending
the coefficient field. -/
theorem two_le_finrank_of_independent_orders [CharZero E] [Differential.ContainConstants k K]
    [FiniteDimensional K Ω[K⁄k]] (P Q : K →ₐ[k] E⟦ℤ⟧)
    (lX X lY Y : K) (nX : X ≠ 0) (nY : Y ≠ 0)
    (hX : lX′ = X′ / X) (hY : lY′ = Y′ / Y)
    (det : (P X).order * (Q Y).order ≠ (P Y).order * (Q X).order) :
    2 ≤ Module.finrank K Ω[K⁄k] := by
  apply two_le_finrank_of_logarithmic_residues (residueAtExpansion P) (residueAtExpansion Q)
    (residueAtExpansion_D P) (residueAtExpansion_D Q) lX X lY Y hX hY
  simp only [logDifferential, residueAtExpansion_log _ _ nX, residueAtExpansion_log _ _ nY]
  exact_mod_cast det

end Residues

end

end GaussianEndpoint
