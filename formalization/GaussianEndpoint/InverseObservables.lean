import GaussianEndpoint.NormalizedEndpoint
import GaussianEndpoint.NormalizedOutputTransfer

/-! Outputs along actual minimizing Gaussian curves for towers containing
both rank-one differential extensions and nonlinear inverse primitives. -/

namespace GaussianEndpoint

open Filter MeromorphicGerm HorizontalMetric NormalizedWitness
open scoped Topology

/-- The five Gaussian coordinates of a Fisher midpoint cannot all belong to one mixed tower. -/
theorem inverse_fisher_midpoint_output :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ RepresentedGaussian F C (fun _ => 1/2) := by
  filter_upwards [on_standardSlice (midpoint_lifts_of (fun _ F => RankOneInverseTower F)
    mixed_endpoint_obstruction)] with p hp he F hf C hc rep
  exact hp he F hf C hc (represented_family_lift rep)

/-- Two samples at s and 2s cannot both be represented, even when s depends on the endpoint. -/
theorem inverse_two_fisher_samples :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
      ∀ (C : ℝ → GaussianCurve) (s : ℝ → ℝ), (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (RepresentedGaussian F C s ∧ RepresentedGaussian F C (fun t => 2*s t)) := by
  filter_upwards [on_standardSlice (two_lifts_of (fun _ F => RankOneInverseTower F)
    mixed_endpoint_obstruction)] with p hp he F hf C s hc hs rep
  exact hp he F hf C s hc hs ⟨represented_family_lift rep.1,represented_family_lift rep.2⟩

/-- Two fixed positive distances along a minimizing path cannot both have Gaussian coordinates represented in a mixed tower. -/
theorem inverse_absolute_fisher_samples :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength) ∧
      ¬ (RepresentedGaussian F C (fun t => d/(C t).fisherLength) ∧
        RepresentedGaussian F C (fun t => (2*d)/(C t).fisherLength)) := by
  obtain ⟨d,hd,obs⟩ := absolute_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  refine ⟨d,hd,?_⟩
  filter_upwards [on_standardSlice obs] with p hp he F hf C hc
  obtain ⟨interior,no⟩ := hp he C hc
  exact ⟨interior,fun rep => no F hf ⟨represented_family_lift rep.1,represented_family_lift rep.2⟩⟩

end GaussianEndpoint
