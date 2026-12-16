import GaussianEndpoint.FiniteMenu
import GaussianEndpoint.NormalizedEndpoint
import GaussianEndpoint.NormalizedOutputTransfer

/-! Actual midpoint and path outputs with arbitrary finite branch selection.
Different candidates may use different allowed fields. -/
namespace GaussianEndpoint
open Filter MeromorphicGerm HorizontalMetric OutputGermField NormalizedWitness
open scoped Topology
noncomputable section

/-- No choice from a finite menu of five-coordinate outputs can agree with the
Fisher midpoint on a punctured neighborhood of the moving endpoint. -/
theorem no_finite_fisher_midpoint_selection {ι : Type*} [Finite ι] :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ (F : ι → IntermediateField (RationalParameter p.1) (At p.1)),
      (∀ i, RankOneInverseTower (F i)) →
      ∀ (menu : (i : ι) → GaussianMenuEntry p.1 (F i)) (C : ℝ → GaussianCurve),
      (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, ∃ i, (menu i).agrees (C t) (1/2) t) := by
  have obs := midpoint_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  filter_upwards [on_standardSlice obs] with p hp he F towers menu C hC hselection
  obtain ⟨i,hi⟩ := finite_gaussian_menu_lift F menu C (fun _ => 1/2) hselection
  exact hp he (F i) (towers i) C hC hi

private theorem paired_menu_lifts {ι : Type*} [Finite ι] {a : ℝ}
    (F : ι → IntermediateField (RationalParameter a) (At a))
    (M N : (i : ι) → GaussianMenuEntry a (F i))
    (C : ℝ → GaussianCurve) (s r : ℝ → ℝ)
    (h : ∀ᶠ t in 𝓝[≠] a, ∃ i, (M i).agrees (C t) (s t) t ∧ (N i).agrees (C t) (r t) t) :
    ∃ i, GaussianLiftValue (F i) C s ∧ GaussianLiftValue (F i) C r := by
  obtain ⟨i,hi⟩ := (Ultrafilter.eventually_exists_iff (f := pointFilter a)).mp (h.filter_mono (Ultrafilter.of_le _))
  exact ⟨i,(M i).liftValue_of_agrees C s (hi.mono fun _ hm => hm.1),
    (N i).liftValue_of_agrees C r (hi.mono fun _ hm => hm.2)⟩

/-- A finite menu cannot choose a pair of Gaussian samples at path fractions
s and 2s, even when the admissible fraction depends on the parameter. -/
theorem no_finite_two_sample_selection {ι : Type*} [Finite ι] :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ (F : ι → IntermediateField (RationalParameter p.1) (At p.1)),
      (∀ i, RankOneInverseTower (F i)) →
      ∀ (M N : (i : ι) → GaussianMenuEntry p.1 (F i)) (C : ℝ → GaussianCurve) (s : ℝ → ℝ),
      (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, ∃ i, (M i).agrees (C t) (s t) t ∧ (N i).agrees (C t) (2*s t) t) := by
  have obs := two_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  filter_upwards [on_standardSlice obs] with p hp he F towers M N C s hC hs hselection
  obtain ⟨i,hi⟩ := paired_menu_lifts F M N C s (fun t => 2*s t) hselection
  exact hp he (F i) (towers i) C s hC hs hi

/-- Two fixed absolute distances along a minimizing path cannot both be
returned by a finite menu of branch pairs in the allowed towers. -/
theorem no_finite_absolute_sample_selection {ι : Type*} [Finite ι] :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ (F : ι → IntermediateField (RationalParameter p.1) (At p.1)),
      (∀ i, RankOneInverseTower (F i)) →
      ∀ (M N : (i : ι) → GaussianMenuEntry p.1 (F i)) (C : ℝ → GaussianCurve),
      (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, ∃ i,
        (M i).agrees (C t) (d/(C t).fisherLength) t ∧ (N i).agrees (C t) (2*d/(C t).fisherLength) t) := by
  obtain ⟨d,hd,obs⟩ := absolute_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  refine ⟨d,hd,?_⟩
  filter_upwards [on_standardSlice obs] with p hp he F towers M N C hC hselection
  obtain ⟨i,hi⟩ := paired_menu_lifts F M N C (fun t => d/(C t).fisherLength)
    (fun t => 2*d/(C t).fisherLength) hselection
  exact (hp he C hC).2 (F i) (towers i) hi

end
end GaussianEndpoint
