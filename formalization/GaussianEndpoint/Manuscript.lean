import GaussianEndpoint.EndpointDistance
import GaussianEndpoint.InverseObservables
import GaussianEndpoint.EndpointOrder
import GaussianEndpoint.FiniteSelection

/-! The bivariate endpoint theorem on the standardized witness.
The admissible fields here are mixed rank-one and inverse-primitive towers. -/
namespace GaussianEndpoint
open Filter MeromorphicGerm HorizontalMetric FisherDistance EndpointDistance
open scoped Topology Differential
noncomputable section

/-- For the standard Gaussian and the target with mean (ε,ε) and covariance
diag(t,2), a constant-speed shortest path exists and is unique on [0,1].
The endpoint distance and its derivative are transcendental over each allowed
field. The midpoint and two fixed, interior absolute-length samples also
obstruct endpoint formulas. The parameter t varies with ε held fixed. -/
theorem bivariate_endpoint_no_go :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      (∃ C : GaussianCurve.Between source (target p.1 2 p.2 p.2), IsMinimizer C ∧
        ∀ P : GaussianCurve.Between source (target p.1 2 p.2 p.2), IsMinimizer P →
        ∀ s ∈ Set.Icc 0 1, P.val.coordinates s = C.val.coordinates s) ∧
      ∃ h : AnalyticAt ℝ (fisherValue p.2) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
          Transcendental F (ofReal (fisherValue p.2) h) ∧
          Transcendental F (ofReal (fisherValue p.2) h)′ ∧
          ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
            (¬ RepresentedGaussian F C (fun _ => 1/2)) ∧
            (∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength) ∧
            ¬ (RepresentedGaussian F C (fun t => d/(C t).fisherLength) ∧
               RepresentedGaussian F C (fun t => (2*d)/(C t).fisherLength)) := by
  obtain ⟨d,hd,ha⟩ := inverse_absolute_fisher_samples
  obtain ⟨_,_,_,hu⟩ := analytic_witness_unique_paths
  refine ⟨d,hd,?_⟩
  filter_upwards [hu,inverse_fisher_distance_obstruction,inverse_fisher_midpoint_output,ha]
    with p unique dist mid arc he
  obtain ⟨C,hC,huniq⟩ := unique he
  obtain ⟨h,ht⟩ := dist he
  refine ⟨⟨C,hC,fun P hp => (huniq P hp).1⟩,h,?_⟩
  intro F tower
  exact ⟨(ht F tower).1,(ht F tower).2,fun P hp => ⟨mid he F tower P hp,arc he F tower P hp⟩⟩

/-- A finite menu of meromorphic scalar formulas from admissible fields
cannot return the Fisher distance, even with parameter-dependent choices. -/
theorem no_finite_distance_selection {ι : Type*} [Finite ι] :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ (F : ι → IntermediateField (RationalParameter p.1) (At p.1)) (g : ι → ℝ → ℝ),
      (∀ i, RankOneInverseTower (F i)) →
      (∀ i, RepresentsIn ((F i).restrictScalars ℂ) (g i)) →
      ∀ᶠ t in 𝓝[≠] p.1, ∀ i, fisherValue p.2 t ≠ g i t := by
  filter_upwards [inverse_fisher_distance_obstruction] with p hp he F g towers hg
  obtain ⟨hd,ht⟩ := hp he
  exact eventually_avoids_finite_branches hd F g (fun i => (ht _ (towers i)).1) hg

end
end GaussianEndpoint
