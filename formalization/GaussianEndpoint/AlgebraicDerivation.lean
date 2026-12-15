import Mathlib.FieldTheory.Differential.Basic

/-! Extend a characteristic-zero field derivation to an arbitrary algebraic
extension by compatibility on its finite intermediate fields. -/
namespace GaussianEndpoint.AlgebraicDerivation

open IntermediateField Differential
open scoped IntermediateField Differential

variable (F : Type*) {L : Type*} [Field F] [Field L] [CharZero F] [Differential F]
    [Algebra F L] [Algebra.IsAlgebraic F L]

/-- Compute the derivative of x in the finite simple field F(x). -/
noncomputable def slope (x : L) : L :=
  ((AdjoinSimple.gen F x)′ : F⟮x⟯)

/-- Computing in any finite intermediate field containing x gives the
same answer, since algebraic embeddings commute with derivation. -/
theorem slope_on (A : IntermediateField F L) [FiniteDimensional F A] (x : A) :
    slope F (x:L) = (x′ : A) := by
  let j := inclusion (adjoin_simple_le_iff.mpr x.property : F⟮(x:L)⟯ ≤ A)
  have h := algHom_deriv' j j.injective (AdjoinSimple.gen F (x:L))
  exact congrArg ((↑) : A → L) h

private theorem slope_add (x y : L) : slope F (x+y) = slope F x + slope F y := by
  let A := adjoin F ({x,y} : Set L)
  let a : A := ⟨x,subset_adjoin F _ (by simp)⟩
  let b : A := ⟨y,subset_adjoin F _ (by simp)⟩
  change slope F ((a+b : A):L) = slope F (a:L) + slope F (b:L)
  rw [slope_on, slope_on, slope_on, map_add]
  exact map_add A.val _ _

private theorem slope_mul (x y : L) : slope F (x*y) = x*slope F y + y*slope F x := by
  let A := adjoin F ({x,y} : Set L)
  let a : A := ⟨x,subset_adjoin F _ (by simp)⟩
  let b : A := ⟨y,subset_adjoin F _ (by simp)⟩
  change slope F ((a*b : A):L) = (a:L)*slope F (b:L) + (b:L)*slope F (a:L)
  rw [slope_on, slope_on, slope_on, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact congrArg₂ (· + ·) (map_mul A.val _ _) (map_mul A.val _ _)

/-- The ordinary differential structure extends on any algebraic field
extension in characteristic zero, including infinite extensions. -/
@[instance_reducible]
noncomputable def extended : Differential L where
  deriv :=
    { toFun := slope F
      map_add' := slope_add F
      map_smul' := by
        intro z x
        let A := F⟮x⟯
        let a := AdjoinSimple.gen F x
        change slope F ((z • a : A) : L) = z • slope F (a:L)
        rw [slope_on, slope_on, map_zsmul]
        exact map_zsmul A.val _ _
      leibniz' := slope_mul F
      map_one_eq_zero' := by
        change slope F ((1 : (⊥ : IntermediateField F L)) : L) = 0
        rw [slope_on, Derivation.map_one_eq_zero]
        rfl }

theorem extended_algebra :
    letI := extended F (L := L)
    DifferentialAlgebra F L := by
  let := extended F (L := L)
  constructor
  intro x
  let A : IntermediateField F L := ⊥
  change slope F ((algebraMap F A x : A) : L) = _
  rw [slope_on, deriv_algebraMap]
  rfl

end GaussianEndpoint.AlgebraicDerivation
