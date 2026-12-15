import GaussianEndpoint.DifferentialSubfield
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! A differential field and any field of ambient constants are linearly
disjoint over the original constants. In particular a transcendence basis
of the differential field survives an extension of constants. -/

namespace GaussianEndpoint.FieldCopies

open IntermediateField
open scoped Differential

section Constants

variable {C B E : Type*} [Field C] [Field B] [Field E]
  [Algebra C B] [Algebra C E] [Algebra B E] [IsScalarTower C B E]
  [Differential B] [Differential E] [DifferentialAlgebra B E]
  [Differential.ContainConstants C B]

/-- Differentiate a normalized relation. Its derivative is supported on
a proper subset, so induction puts the normalized coefficients in C. -/
theorem independent_constants {ι : Type*} {v : ι → E}
    (hc : ∀ i, (v i)′ = 0) (ind : LinearIndependent C v) : LinearIndependent B v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro g hg i hi
    by_contra hn
    let a (j : ι) := (g i)⁻¹ * g j
    have ai : a i = 1 := inv_mul_cancel₀ hn
    have ha : ∑ j ∈ s, a j • v j = 0 := by
      simp only [a, mul_smul, ← Finset.smul_sum, hg, smul_zero]
    have ds : ∑ j ∈ s, (a j)′ • v j = 0 := by
      have h := congrArg Differential.deriv ha
      simpa [Algebra.smul_def, Derivation.leibniz, hc, deriv_algebraMap, mul_comm] using h
    have de : ∑ j ∈ s.erase i, (a j)′ • v j = 0 := by
      rw [← Finset.add_sum_erase _ _ hi, ai, Derivation.map_one_eq_zero,
        zero_smul, zero_add] at ds
      exact ds
    have da (j : ι) (hj : j ∈ s) : (a j)′ = 0 := by
      by_cases h : j = i
      · rw [h,ai,Derivation.map_one_eq_zero]
      exact ih _ (Finset.erase_ssubset hi) _ de j (Finset.mem_erase.mpr ⟨h,hj⟩)
    choose! b hb using fun j hj ↦ mem_range_of_deriv_eq_zero C (da j hj)
    have rel : ∑ j ∈ s, b j • v j = 0 := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans ha
      rw [← algebraMap_smul B, hb j hj]
    have zero := linearIndependent_iff'.mp ind s b rel i hi
    have eq := hb i hi
    rw [zero, map_zero, ai] at eq
    exact zero_ne_one eq

/-- The intermediate field L may be any extension of C by constants in E. -/
theorem disjoint_constants (L : IntermediateField C E) (hL : ∀ x : L, (x : E)′ = 0) :
    L.LinearDisjoint B := by
  let b := Module.Free.chooseBasis C L
  apply IntermediateField.LinearDisjoint.of_basis_left b
  apply independent_constants (C := C) (fun i ↦ hL (b i))
  exact b.linearIndependent.map' L.val.toLinearMap (LinearMap.ker_eq_bot.mpr L.val.injective)

theorem independent_over_constants (L : IntermediateField C E)
    (hL : ∀ x : L, (x : E)′ = 0) {ι : Type*} {t : ι → B} (ht : AlgebraicIndependent C t) :
    AlgebraicIndependent L (algebraMap B E ∘ t) := by
  let b := MvPolynomial.basisMonomials ι C
  let f := (MvPolynomial.aeval t : MvPolynomial ι C →ₐ[C] B).toLinearMap
  have lin : LinearIndependent C (f ∘ b) := b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp ht))
  have h := (disjoint_constants L hL).linearIndependent_right' lin
  let g := (MvPolynomial.aeval (algebraMap B E ∘ t) : MvPolynomial ι L →ₐ[L] E).toLinearMap
  apply algebraicIndependent_iff_injective_aeval.mpr
  apply LinearMap.injective_of_linearIndependent (f := g) (MvPolynomial.basisMonomials ι L).span_eq
  convert h using 1
  funext n
  simp [g, b, f, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, Finsupp.prod]

end Constants

/-- Transport algebraicity across an ordinary embedding, allowing the
target coefficient field to be larger than the image of the generators. -/
theorem algebraic_image {k K L M : Type*} [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra L M] (f : K →+* M) (A : IntermediateField L M)
    (base : ∀ a : k, f (algebraMap k K a) ∈ A) {s : Set K}
    (gens : ∀ a ∈ s, f a ∈ A) {x : K} (hx : IsAlgebraic (adjoin k s) x) :
    IsAlgebraic A (f x) := by
  let F := adjoin k s
  have sub (a : F) : f a ∈ A := by
    obtain ⟨y,hy⟩ := a
    change f y ∈ A
    induction hy using adjoin_induction with
    | mem y hy => exact gens _ hy
    | algebraMap y => exact base y
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
    | inv y _ hy => rw [map_inv₀]; exact inv_mem hy
  let g : F →+* A := (f.comp (algebraMap F K)).codRestrict A.toSubalgebra sub
  exact hx.ringHom_of_comp_eq g f g.injective rfl

/-- Extend an assignment on a transcendence basis to a field embedding
into an algebraically closed target. -/
theorem embed_on_basis {L E V ι : Type*} [Field L] [Field E] [Field V]
    [Algebra L E] [Algebra L V] [IsAlgClosed V] {x : ι → E} {y : ι → V}
    (hx : AlgebraicIndependent L x) (hy : AlgebraicIndependent L y)
    (gen : Algebra.IsAlgebraic (adjoin L (Set.range x)) E) :
    ∃ σ : E →ₐ[L] V, ∀ j, σ (x j) = y j := by
  let A := adjoin L (Set.range x)
  let W := adjoin L (Set.range y)
  let e : A ≃ₐ[L] W := hx.aevalEquivField.symm.trans hy.aevalEquivField
  let f : A →ₐ[L] V := W.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  let : IsScalarTower L A V := IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  let σ : E →ₐ[A] V := IsAlgClosed.lift
  refine ⟨σ.restrictScalars L, fun j ↦ ?_⟩
  let z := algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L)) (MvPolynomial.X j)
  have atX : algebraMap A E (hx.aevalEquivField z) = x j := by
    exact (hx.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X x j)
  rw [← atX]
  change σ (algebraMap A E _) = _
  rw [σ.commutes]
  change (hy.aevalEquivField (hx.aevalEquivField.symm (hx.aevalEquivField z)) : V) = _
  rw [AlgEquiv.symm_apply_apply]
  exact (hy.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X y j)

/-- The ordinary copy can be taken in any algebraically closed extension
of the enlarged constant field L with enough independent elements.
The embedding fixes L and sends the selected basis of B to those elements. -/
theorem constant_copy {C B E V ι : Type*} [Field C] [Field B] [Field E] [Field V]
    [Algebra C B] [Algebra C E] [Algebra B E] [IsScalarTower C B E]
    [Differential B] [Differential E] [DifferentialAlgebra B E]
    [Differential.ContainConstants C B]
    (L : IntermediateField C E) (hL : ∀ x : E, x ∈ L ↔ x′ = 0)
    [Algebra L V] [IsAlgClosed V]
    (gen : ∀ x : E, IsAlgebraic (adjoin B {c : E | c′ = 0}) x)
    {t : ι → B} (ht : IsTranscendenceBasis C t) {y : ι → V} (hy : AlgebraicIndependent L y) :
    ∃ σ : E →ₐ[L] V, ∀ j, σ (algebraMap B E (t j)) = y j := by
  have hi := independent_over_constants L (fun x ↦ (hL x).mp x.property) ht.1
  apply embed_on_basis hi hy
  let A := adjoin L (Set.range (algebraMap B E ∘ t))
  have alg (b : B) : IsAlgebraic A (algebraMap B E b) := by
    apply algebraic_image (algebraMap B E) A (k := C) (s := Set.range t)
    · intro a
      rw [← IsScalarTower.algebraMap_apply C B E, IsScalarTower.algebraMap_apply C L E]
      exact A.algebraMap_mem _
    · rintro _ ⟨j,rfl⟩
      exact subset_adjoin _ _ ⟨j,rfl⟩
    exact ht.isAlgebraic_field.1 b
  constructor
  intro x
  let W := algebraicClosure A E
  have h : IsAlgebraic W x := by
    apply algebraic_image (RingHom.id E) W _ _ (gen x)
    · exact fun b ↦ mem_algebraicClosure_iff.mpr (alg b)
    · intro c hc
      exact W.algebraMap_mem (⟨c,A.algebraMap_mem (⟨c,(hL c).mpr hc⟩ : L)⟩ : A)
  exact (isIntegral_trans (R := A) x h.isIntegral).isAlgebraic

end GaussianEndpoint.FieldCopies
