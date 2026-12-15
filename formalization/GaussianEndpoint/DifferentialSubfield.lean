import GaussianEndpoint.AlgebraicDerivation
import Mathlib.FieldTheory.AlgebraicClosure

/-! Restricting ambient derivatives to differential intermediate fields and
their relative algebraic closures. -/

namespace GaussianEndpoint

open scoped Differential

variable {B H : Type*} [Field B] [Field H] [Algebra B H] [Differential H]

/-- Membership in the intermediate field is preserved by the ambient derivative. -/
def DifferentiallyClosed (F : IntermediateField B H) : Prop := ∀ x ∈ F, x′ ∈ F

/-- Restriction of the ambient derivation to a subfield stable under differentiation. -/
@[instance_reducible] noncomputable def restrictedDifferential (F : IntermediateField B H) (h : DifferentiallyClosed F) :
    Differential F where
  deriv := {
    toFun := fun x => ⟨(x : H)′, h x x.property⟩
    map_add' := fun x y => Subtype.ext (map_add Differential.deriv (x : H) (y : H))
    map_smul' := fun n x => Subtype.ext (map_zsmul Differential.deriv.toAddMonoidHom n (x : H))
    map_one_eq_zero' := Subtype.ext Differential.deriv.map_one_eq_zero
    leibniz' := fun x y => Subtype.ext (Differential.deriv.leibniz (x : H) (y : H)) }

theorem restrictedDifferential_algebra (F : IntermediateField B H) (h : DifferentiallyClosed F) :
    letI := restrictedDifferential F h
    DifferentialAlgebra F H :=
  letI := restrictedDifferential F h
  ⟨fun _ => rfl⟩

/-- The ambient derivative of any element algebraic over a differential
subfield is again algebraic over that subfield. -/
theorem isAlgebraic_deriv [CharZero B] [Differential B] [DifferentialAlgebra B H]
    {z : H} (hz : IsAlgebraic B z) : IsAlgebraic B z′ := by
  let A := algebraicClosure B H
  let := AlgebraicDerivation.extended B (L := A)
  let : DifferentialAlgebra B A := AlgebraicDerivation.extended_algebra _
  let x : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have h : ((x′ : A) : H) = z′ := Differential.algHom_deriv' A.val A.val.injective x
  rw [← h]
  exact mem_algebraicClosure_iff.1 (x′).property

theorem differentiallyClosed_algebraicClosure [CharZero B]
    (F : IntermediateField B H) (h : DifferentiallyClosed F) :
    DifferentiallyClosed ((algebraicClosure F H).restrictScalars B) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap B F).injective
  let := restrictedDifferential F h
  let : DifferentialAlgebra F H := restrictedDifferential_algebra F h
  intro z hz
  exact mem_algebraicClosure_iff.2 (isAlgebraic_deriv (mem_algebraicClosure_iff.1 hz))

omit [Differential H] in
/-- Algebraicity over B(w) descends to algebraicity over a larger intermediate
field G whenever w is algebraic over G. -/
theorem isAlgebraic_over_stage (G : IntermediateField B H) {w z : H}
    (hw : IsAlgebraic G w) (hz : IsAlgebraic (IntermediateField.adjoin B {w}) z) :
    IsAlgebraic G z := by
  let A := algebraicClosure G H
  let A₀ := A.restrictScalars B
  have inc : IntermediateField.adjoin B {w} ≤ A₀ :=
    IntermediateField.adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.2 hw)
  let := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  let : IsScalarTower (IntermediateField.adjoin B {w}) A₀ H :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ha : IsAlgebraic A₀ z := hz.extendScalars (algebraMap (IntermediateField.adjoin B {w}) A₀).injective
  exact (isIntegral_trans (R := G) z (show IsIntegral A z from ha.isIntegral)).isAlgebraic

end GaussianEndpoint
