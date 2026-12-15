import GaussianEndpoint.Tower

/-! Transport a tower through algebraic enlargement of its coefficient field.
This permits a theorem proved over algebraic endpoint germs to be applied to
towers which start with only the rational endpoint parameter. -/
namespace GaussianEndpoint
open IntermediateField
open scoped Differential
noncomputable section

variable {B H : Type*} [Field B] [Field H] [Algebra B H] [Differential H]

/-- Regard the relative algebraic closure of each stage as a field above the
enlarged coefficient field. -/
def closedStage (F : IntermediateField B H) : IntermediateField (algebraicClosure B H) H :=
  extendScalars (algebraicClosure.le_restrictScalars B F H)

theorem closedStage_mono {F G : IntermediateField B H} (inc : F ≤ G) :
    closedStage F ≤ closedStage G := by
  letI := (inclusion inc).toRingHom.toAlgebra
  letI : IsScalarTower F G H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact algebraicClosure.le_restrictScalars F G H

theorem closedStage_degree {F G : IntermediateField B H} (inc : F ≤ G)
    (degree : RankOneStep inc) : RankOneStep (closedStage_mono inc) := by
  let FF := algebraicClosure F H
  let GG := algebraicClosure G H
  letI := (inclusion inc).toRingHom.toAlgebra
  letI : Algebra F GG := ((algebraMap G GG).comp (algebraMap F G)).toAlgebra
  letI : IsScalarTower F G GG := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra FF GG := (inclusion (closedStage_mono inc)).toRingHom.toAlgebra
  letI : IsScalarTower F FF GG := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Algebra.trdeg FF GG ≤ 1
  have h₁ := trdeg_add_eq F G (A := GG)
  have h₂ := trdeg_add_eq F FF (A := GG)
  rw [trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic G H), add_zero] at h₁
  rw [trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic F H), zero_add] at h₂
  rw [h₂, ← h₁]
  exact degree

theorem RankOneTower.closedStage [CharZero B] {F : IntermediateField B H} (tower : RankOneTower F) :
    RankOneTower (GaussianEndpoint.closedStage F) := by
  induction tower with
  | base =>
    have hb : GaussianEndpoint.closedStage (⊥ : IntermediateField B H) = ⊥ := by
      apply bot_unique
      intro x hx
      have ha : IsAlgebraic (⊥ : IntermediateField B H) x := mem_algebraicClosure_iff.mp hx
      have h := (isIntegral_trans (R := B) x ha.isIntegral).isAlgebraic
      exact mem_bot.mpr ⟨⟨x,mem_algebraicClosure_iff.mpr h⟩,rfl⟩
    rw [hb]
    exact .base
  | @step F G prev inc hc degree ih =>
    have hg : DifferentiallyClosed (GaussianEndpoint.closedStage G) := by
      intro x hx
      exact differentiallyClosed_algebraicClosure G hc x hx
    exact .step ih (closedStage_mono inc) hg (closedStage_degree inc degree)

omit [Differential H] in
theorem transcendental_of_closedStage {F : IntermediateField B H} {x : H}
    (h : Transcendental (closedStage F) x) : Transcendental F x := by
  change Transcendental (algebraicClosure F H) x at h
  exact h.restrictScalars (algebraMap F (algebraicClosure F H)).injective

end
end GaussianEndpoint
