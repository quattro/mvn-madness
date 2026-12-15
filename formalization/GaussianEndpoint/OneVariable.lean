import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The upper bound on relative differentials for one-variable function fields.
The proof works even if the extension over the simple field is infinite algebraic. -/

namespace GaussianEndpoint

open Polynomial IntermediateField
open scoped IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {M : Type*} [AddCommGroup M] [Module K M] [Module k M]

/-- A relative derivation that kills a generator vanishes on its simple field. -/
theorem derivation_zero_on_simple (δ : Derivation k K M) (w : K) (hw : δ w = 0)
    (a : k⟮w⟯) : δ (a : K) = 0 := by
  apply IntermediateField.adjoin_induction (motive := fun a _ => δ a = 0)
    (s := {w}) (x := (a : K)) (h := a.property)
  · intro x hx
    simpa [Set.mem_singleton_iff.mp hx] using hw
  · exact δ.map_algebraMap
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro x _ hx
    simp [Derivation.leibniz_inv, hx]
  · intro x y _ _ hx hy
    simp [Derivation.leibniz, hx, hy]

/-- Uniqueness of extension of the zero derivation across separable algebraic elements. -/
theorem derivation_zero_of_separable_simple (δ : Derivation k K M) (w : K) (hw : δ w = 0)
    (x : K) (hx : IsSeparable k⟮w⟯ x) : δ x = 0 := by
  let δ' : Derivation k⟮w⟯ K M :=
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := by
        intro r y
        rw [Algebra.smul_def, Derivation.leibniz]
        change (r : K) • δ y + y • δ (r : K) = r • δ y
        rw [derivation_zero_on_simple δ w hw r, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz }
  let p := minpoly k⟮w⟯ x
  have hroot : aeval x p = 0 := minpoly.aeval _ _
  have hd : aeval x p.derivative ≠ 0 := hx.aeval_derivative_ne_zero hroot
  have h := δ'.map_aeval p x
  rw [hroot, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hd

/-- Over a field separably algebraic over k(w), every relative differential is a
multiple of dw. We prove this using the universal derivation modulo that span. -/
theorem span_parameter_differential (w : K) (hsep : ∀ x : K, IsSeparable k⟮w⟯ x) :
    Submodule.span K {KaehlerDifferential.D k K w} = ⊤ := by
  let S := Submodule.span K {KaehlerDifferential.D k K w}
  let δ := S.mkQ.compDer (KaehlerDifferential.D k K)
  have hw : δ w = 0 := Submodule.Quotient.mk_eq_zero S |>.2 (Submodule.subset_span (by simp))
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero S).1 (derivation_zero_of_separable_simple δ w hw x (hsep x))

theorem finrank_differentials_le_one (w : K) (hsep : ∀ x : K, IsSeparable k⟮w⟯ x) :
    Module.finrank K Ω[K⁄k] ≤ 1 := by
  rw [← finrank_top K, ← span_parameter_differential w hsep]
  simpa using finrank_span_le_card ({KaehlerDifferential.D k K w} : Set Ω[K⁄k])

end GaussianEndpoint
