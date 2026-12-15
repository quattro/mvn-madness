import GaussianEndpoint.AdmissibleTower
import GaussianEndpoint.StrongEndpoint

namespace GaussianEndpoint.FieldCopies
open IntermediateField MeromorphicGerm Filter OutputGermField
open scoped IntermediateField Differential Topology
noncomputable section

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Differential K]
    {A F : IntermediateField k K}

/-- The initial field of the induction can already contain algebraic
endpoint coefficients. All subsequent extensions live in the same field. -/
theorem Reach.obstruction [CharZero k] [Differential A] [DifferentialAlgebra A K]
    [Differential.ContainConstants A K]
    (ha : DifferentiallyClosed A) (t : Reach A F) (d : SpectralLogData A K)
    (hw : Transcendental A d.w) (hr : IsAlgebraic A⟮d.R⟯ d.w) :
    Transcendental F d.w := by
  have constants {G : IntermediateField k K} (i : A ≤ G) : Differential.ContainConstants G K :=
    ⟨fun {x} hx ↦ by
      obtain ⟨a,rfl⟩ := mem_range_of_deriv_eq_zero A hx
      exact ⟨inclusion i a,rfl⟩⟩
  induction t with
  | base => exact hw
  | @rankOne F G prev inc closed degree ih =>
    let B := extendScalars prev.le
    let C := extendScalars (prev.le.trans inc)
    have cl := Reach.closed ha prev
    exact d.transcendental_step (F := B) (G := C) inc (fun x hx ↦ cl x hx) (fun x hx ↦ closed x hx) degree ih
  | @inverse F prev closed T H p b hp hc hH hb dt dh ih =>
    let B := extendScalars prev.le
    let := restrictedDifferential F closed
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F closed
    let := constants prev.le
    let D : SpectralLogData F K := d.extendBase B
    have hrF : IsAlgebraic F⟮D.R⟯ D.w := d.ratio_recovery_over B hr
    exact D.transcendental_inverse ih hrF
      T H p b hp hc hH hb dt dh
  | @normal F G prev inc closed n ih =>
    let B := extendScalars prev.le
    let := restrictedDifferential F (prev.closed ha)
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F _
    let := constants prev.le
    let D : SpectralLogData F K := d.extendBase B
    have hrF : IsAlgebraic F⟮D.R⟯ D.w := d.ratio_recovery_over B hr
    exact transcendental_strongly_normal D ih hrF
      (extendScalars inc) (fun x hx ↦ closed x hx) n

local instance (a : ℝ) : Differential (RationalParameter a) :=
  restrictedDifferential _ (rationalParameter_closed a)
local instance (a : ℝ) : DifferentialAlgebra (RationalParameter a) (At a) :=
  restrictedDifferential_algebra _ (rationalParameter_closed a)
local instance (a : ℝ) : CharZero (RationalParameter a) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (RationalParameter a)).injective

abbrev formulas : GermFieldClass := fun _ E ↦ Admissible E

theorem admissible_obstruction {a : ℝ} (d : SpectralLogData (Coefficients a) (At a))
    (hw : Transcendental (Coefficients a) d.w)
    (hr : IsAlgebraic (Coefficients a)⟮d.R⟯ d.w)
    (E : IntermediateField (RationalParameter a) (At a)) (t : Admissible E) :
    Transcendental E d.w := by
  let B := algebraicClosure (RationalParameter a) (At a)
  have hb : DifferentiallyClosed B := coefficients_closed a
  let : Differential B := inferInstanceAs (Differential (Coefficients a))
  let : DifferentialAlgebra B (At a) := inferInstanceAs (DifferentialAlgebra (Coefficients a) (At a))
  let : Differential.ContainConstants B (At a) :=
    inferInstanceAs (Differential.ContainConstants (Coefficients a) (At a))
  have h := Reach.obstruction hb (Admissible.over hb t) d hw hr
  let J := B ⊔ E
  let := (inclusion (show E ≤ J from le_sup_right)).toRingHom.toAlgebra
  let : IsScalarTower E J (At a) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact h.restrictScalars (algebraMap E J).injective

theorem all_witness : MinimizingGermObstruction formulas := by
  obtain ⟨g,ha,h0,hs⟩ := minimizing_spectral_data
  refine ⟨g,ha,h0,?_⟩
  filter_upwards [hs] with p hp he
  obtain ⟨hm,h,W,hw,ht,hr⟩ := hp he
  refine ⟨hm,h,?_⟩
  rw [← hw]
  exact admissible_obstruction W ht hr

theorem all_normalized : NormalizedWitness.GermObstruction formulas := by
  obtain ⟨g,ha,h0,hs⟩ := NormalizedWitness.minimizing_spectral_data
  refine ⟨g,ha,h0,?_⟩
  filter_upwards [hs] with p hp he
  obtain ⟨hm,h,W,hw,ht,hr⟩ := hp he
  refine ⟨hm,h,?_⟩
  rw [← hw]
  exact admissible_obstruction W ht hr

open NormalizedWitness

theorem all_distance :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∃ hd : AnalyticAt ℝ (fun t => NormalizedDistance.fisher (t,p.2)) p.1,
        ∀ E : IntermediateField (RationalParameter p.1) (At p.1), Admissible E →
          Transcendental E (ofReal _ hd) ∧ Transcendental E (ofReal _ hd)′ :=
  NormalizedDistance.distance_of_obstruction formulas all_normalized
    (fun _ E t x hx ↦ differentiallyClosed_algebraicClosure E (Admissible.closed t) x hx)

end
end GaussianEndpoint.FieldCopies
