import GaussianEndpoint.StronglyNormal

/-! Finite towers alternating blocks of rank-one and inverse-primitive
steps with ordinary strongly normal steps. -/
namespace GaussianEndpoint.FieldCopies

open IntermediateField
open scoped IntermediateField Differential

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Differential K]

/-- A block may be empty. A normal step uses only the containment of
differential copies after adjoining the ambient constants. -/
inductive Tower : IntermediateField k K → Prop
  | initial {F : IntermediateField k K} (t : RankOneInverseTower F) : Tower F
  | block {F : IntermediateField k K} (prev : Tower F) {G : IntermediateField F K}
      (t : RankOneInverseTower G) : Tower (G.restrictScalars k)
  | normal {F : IntermediateField k K} (prev : Tower F) {G : IntermediateField F K}
      (closed : DifferentiallyClosed G)
      (copies : letI := restrictedDifferential G closed; ConstantCompositum F G) :
      Tower (G.restrictScalars k)

variable [Differential k] [DifferentialAlgebra k K]

theorem Tower.closed {F : IntermediateField k K} (t : Tower F) : DifferentiallyClosed F := by
  induction t with
  | initial t => exact t.closed
  | @block F _ G t ih =>
    let := restrictedDifferential F ih
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F ih
    exact fun x hx ↦ t.closed x hx
  | normal _ closed _ _ => exact fun x hx ↦ closed x hx

/-- The spectral obstruction for all three kinds of stage, in any order. -/
theorem transcendental_over_tower [CharZero k] [Differential.ContainConstants k K]
    (d : SpectralLogData k K) (hw : Transcendental k d.w) (hr : IsAlgebraic k⟮d.R⟯ d.w)
    {F : IntermediateField k K} (t : Tower F) : Transcendental F d.w := by
  have constants (F : IntermediateField k K) : Differential.ContainConstants F K :=
    ⟨fun {x} hx ↦ by
      obtain ⟨a,ha⟩ := mem_range_of_deriv_eq_zero k hx
      exact ⟨algebraMap k F a,ha⟩⟩
  induction t with
  | initial t => exact transcendental_over_rank_one_inverse_tower d hw hr t
  | @block F prev G t ih =>
    let := restrictedDifferential F prev.closed
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F prev.closed
    let := constants F
    exact transcendental_over_rank_one_inverse_tower (d.extendBase F) ih
      (d.ratio_recovery_over F hr) t
  | @normal F prev G closed copies ih =>
    let := restrictedDifferential F prev.closed
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F prev.closed
    let := constants F
    exact transcendental_strongly_normal (d.extendBase F) ih
      (d.ratio_recovery_over F hr) G closed copies

end GaussianEndpoint.FieldCopies
