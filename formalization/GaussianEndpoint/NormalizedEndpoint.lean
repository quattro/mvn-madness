import GaussianEndpoint.InverseTower
import GaussianEndpoint.EndpointOrder

/-! The obstruction and exact differential order of the minimizing coordinate
on the normalized four-parameter bivariate endpoint family. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter IntermediateField MeromorphicGerm SpectralEnergy
open scoped Topology IntermediateField Differential
noncomputable section

theorem mixed_endpoint_obstruction :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
      ∀ᶠ p in 𝓝 base, positiveMeans p →
        (let M := fun w => logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w)
         (∀ w, M (g p) ≤ M w) ∧ (∀ w, M w = M (g p) ↔ w = g p)) ∧
        ∃ hw : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
            Transcendental F (ofReal _ hw) := by
  obtain ⟨g,hg,h0,hn⟩ := minimizing_spectral_data
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [hn] with p hp huv
  obtain ⟨min,hw,d,ew,ht,hr⟩ := hp huv
  exact ⟨min,hw,fun F tower => ew ▸ transcendental_of_closedStage
    (transcendental_over_rank_one_inverse_tower d ht hr tower.closedStage)⟩

theorem minimizing_fiber_exact_order :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
      ∀ᶠ p in 𝓝 base, positiveMeans p →
        (let M := fun w => logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w)
         (∀ w, M (g p) ≤ M w) ∧ (∀ w, M w = M (g p) ↔ w = g p)) ∧
        ∃ hw : AnalyticAt ℝ (fun t => g (t,p.2)) p.1, let w := ofReal _ hw
          Transcendental (RationalParameter p.1)⟮w⟯ w′ ∧
            IsAlgebraic ((RationalParameter p.1)⟮w⟯)⟮w′⟯ w′′ := by
  obtain ⟨g,hg,h0,hn⟩ := minimizing_spectral_data
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [hn] with p hp huv
  obtain ⟨min,hw,d,ew,ht,hr⟩ := hp huv
  exact ⟨min,hw,ew ▸ EndpointOrder.exact_order d ht hr⟩

end
end GaussianEndpoint.NormalizedWitness
