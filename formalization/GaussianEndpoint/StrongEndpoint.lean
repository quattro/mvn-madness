import GaussianEndpoint.StrongTower
import GaussianEndpoint.FisherArcOutput
import GaussianEndpoint.NormalizedEndpoint
import GaussianEndpoint.NormalizedDistance

/-! Apply the three-stage obstruction to the actual Gaussian germs.
All coordinates of an evaluation may use one common tower. -/
namespace GaussianEndpoint.FieldCopies

open Filter MeromorphicGerm HorizontalMetric FisherDistance OutputGermField
open scoped Topology

/-- The represented differential field is contained in a tower over the algebraic
endpoint germs. This also allows a formula to omit some intermediate values. -/
def allowed : GermFieldClass := fun a F ↦
  DifferentiallyClosed F ∧ ∃ G : IntermediateField (Coefficients a) (At a), Tower G ∧ ∀ x ∈ F, x ∈ G

theorem allowed_of_rank_one_inverse {a : ℝ}
    {F : IntermediateField (RationalParameter a) (At a)} (t : RankOneInverseTower F) :
    allowed a F := by
  let := restrictedDifferential _ (rationalParameter_closed a)
  let : DifferentialAlgebra (RationalParameter a) (At a) :=
    restrictedDifferential_algebra _ (rationalParameter_closed a)
  exact ⟨t.closed,closedStage F, .initial t.closedStage,
    fun x hx ↦ (algebraicClosure F (At a)).algebraMap_mem (⟨x,hx⟩ : F)⟩

private theorem restrict_field {a : ℝ} {x : At a}
    (h : ∀ G : IntermediateField (Coefficients a) (At a), Tower G → Transcendental G x)
    (F : IntermediateField (RationalParameter a) (At a)) (hf : allowed a F) :
    Transcendental F x := by
  obtain ⟨_,G,t,sub⟩ := hf
  let f : F →+* G := (algebraMap F (At a)).codRestrict G.toSubalgebra (fun z ↦ sub z z.property)
  exact fun ha ↦ h G t (ha.ringHom_of_comp_eq f (RingHom.id (At a)) f.injective rfl)

theorem witness : MinimizingGermObstruction allowed := by
  obtain ⟨g,ha,h0,hs⟩ := minimizing_spectral_data
  refine ⟨g,ha,h0,?_⟩
  filter_upwards [hs] with p hp he
  obtain ⟨hm,h,W,hw,ht,hr⟩ := hp he
  refine ⟨hm,h,restrict_field ?_⟩
  rw [← hw]
  exact fun _ t ↦ transcendental_over_tower W ht hr t

/-- The same obstruction with the two target means and variances varying
independently in the normalized chart. -/
theorem normalized_witness : NormalizedWitness.GermObstruction allowed := by
  obtain ⟨g,ha,h0,hs⟩ := NormalizedWitness.minimizing_spectral_data
  refine ⟨g,ha,h0,?_⟩
  filter_upwards [hs] with p hp he
  obtain ⟨hm,h,W,hw,ht,hr⟩ := hp he
  refine ⟨hm,h,restrict_field ?_⟩
  rw [← hw]
  exact fun _ t ↦ transcendental_over_tower W ht hr t

/-- A single common tower cannot represent the five midpoint coordinates
or both samples at a positive fraction and twice that fraction. -/
theorem path_obstruction :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
        (¬ RepresentedGaussian F C (fun _ => 1/2)) ∧
        ∀ s : ℝ → ℝ, (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
          ¬ (RepresentedGaussian F C s ∧ RepresentedGaussian F C (fun t => 2*s t)) := by
  filter_upwards [fisher_midpoint_output_of allowed witness, two_fisher_samples_of allowed witness]
    with p mid pair he F hf C hc
  exact ⟨mid he F hf C hc,fun s ↦ pair he F hf C s hc⟩

open NormalizedWitness
open scoped Differential

/-- The Fisher distance and its derivative in the first variance coordinate
are transcendental over each allowed field in the normalized chart. -/
theorem distance_obstruction :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∃ hd : AnalyticAt ℝ (fun t => NormalizedDistance.fisher (t,p.2)) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
          Transcendental F (ofReal _ hd) ∧ Transcendental F (ofReal _ hd)′ :=
  NormalizedDistance.distance_of_obstruction allowed normalized_witness
    (fun _ F h x hx ↦ differentiallyClosed_algebraicClosure F h.1 x hx)

end GaussianEndpoint.FieldCopies
