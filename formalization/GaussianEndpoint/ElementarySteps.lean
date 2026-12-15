import GaussianEndpoint.Tower
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Primitive and exponential adjunctions in a concrete differential tower. -/
namespace GaussianEndpoint
open IntermediateField
open scoped IntermediateField Differential IntermediateField.algebraAdjoinAdjoin
noncomputable section
variable {B H : Type*} [Field B] [Field H] [Algebra B H]

theorem trdeg_simple_le_one (z : H) : Algebra.trdeg B B⟮z⟯ ≤ 1 := by
  let u := AdjoinSimple.gen B z
  have htop : B⟮u⟯ = ⊤ := by
    apply lift_injective B⟮z⟯
    rw [lift_adjoin_simple, lift_top]
    rfl
  letI : Algebra.IsAlgebraic (Algebra.adjoin B {u}) B⟮z⟯ := ⟨fun x => by
    have hx : x ∈ B⟮u⟯ := htop ▸ mem_top
    exact (isAlgebraic_algebraMap_iff (algebraMap B⟮u⟯ B⟮z⟯).injective).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin B {u}) (⟨x,hx⟩ : B⟮u⟯))⟩
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk B ({u} : Set B⟮z⟯)

private theorem contains_base (F : IntermediateField B H) (z : H) :
    F ≤ (F⟮z⟯).restrictScalars B := fun x hx => F⟮z⟯.algebraMap_mem (⟨x,hx⟩ : F)

variable [Differential H] [Differential B] [DifferentialAlgebra B H]

/-- A single adjunction is a permitted rank-one step whenever the derivative
of the generator belongs to the generated field. -/
theorem RankOneTower.adjoin {F : IntermediateField B H} (tower : RankOneTower F)
    (z : H) (hz : z′ ∈ F⟮z⟯) : RankOneTower ((F⟮z⟯).restrictScalars B) := by
  apply RankOneTower.step tower (contains_base F z) _ (trdeg_simple_le_one z (B := F))
  intro x hx
  apply IntermediateField.adjoin_induction (motive := fun y _ => y′ ∈ F⟮z⟯)
    (s := {z}) (x := x) (h := hx)
  · intro x h
    simpa [Set.mem_singleton_iff.mp h] using hz
  · intro a
    exact contains_base F z (tower.closed _ a.property)
  · intro x y _ _ dx dy
    rw [map_add]
    exact add_mem dx dy
  · intro x hx dx
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) dx
  · intro x y hx hy dx dy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

/-- This includes any local primitive and hence a local logarithm of an
element of the preceding differential field. -/
theorem RankOneTower.primitive {F : IntermediateField B H} (tower : RankOneTower F)
    (z : H) (h : z′ ∈ F) : RankOneTower ((F⟮z⟯).restrictScalars B) :=
  tower.adjoin z (contains_base F z h)

/-- This includes any local exponential whose exponent lies in the preceding field. -/
theorem RankOneTower.exponential {F : IntermediateField B H} (tower : RankOneTower F)
    (z : H) (hz : z ≠ 0) (h : z′/z ∈ F) : RankOneTower ((F⟮z⟯).restrictScalars B) := by
  apply tower.adjoin
  exact div_mul_cancel₀ z′ hz ▸ mul_mem (contains_base F z h) (mem_adjoin_simple_self F z)

end
end GaussianEndpoint
