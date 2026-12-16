import GaussianEndpoint.NormalizedDistance

/-! Fisher distance on the slice with covariance diag(t, 2) and mean (e, e). -/
namespace GaussianEndpoint.EndpointDistance
open Filter MeromorphicGerm NormalizedWitness
open scoped Topology Differential
noncomputable section

def fisherValue (e t : ℝ) := (FisherDistance.distance t 2 e e).toReal

/-- The Fisher distance and its endpoint derivative on every nearby nonzero-mean
slice are transcendental over every finite mixed tower of rank-one differential
extensions and inverse primitives of exponentials of constant-coefficient
polynomials. The distance is the Gaussian path-length infimum. -/
theorem inverse_fisher_distance_obstruction :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∃ hd : AnalyticAt ℝ (fisherValue p.2) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
          Transcendental F (ofReal (fisherValue p.2) hd) ∧
          Transcendental F (ofReal (fisherValue p.2) hd)′ :=
  on_standardSlice NormalizedDistance.inverse_fisher_distance_obstruction

/-- In particular, the distance and its derivative are missed by every finite
tower of differential steps of ordinary transcendence degree at most one. -/
theorem rank_one_fisher_distance_obstruction :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∃ hd : AnalyticAt ℝ (fisherValue p.2) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
          Transcendental F (ofReal (fisherValue p.2) hd) ∧
          Transcendental F (ofReal (fisherValue p.2) hd)′ := by
  filter_upwards [inverse_fisher_distance_obstruction] with p h he
  obtain ⟨hd,ht⟩ := h he
  exact ⟨hd,fun F tower => ht F tower.withInverse⟩

end
end GaussianEndpoint.EndpointDistance
