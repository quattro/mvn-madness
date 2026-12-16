import GaussianEndpoint.NormalizedGerms
import GaussianEndpoint.TowerBaseChange

/-! The rank-one tower obstruction for the actual minimizing coordinate of
the bivariate Gaussian endpoint family. -/
namespace GaussianEndpoint
open Filter IntermediateField MeromorphicGerm
open NormalizedWitness (standardSlice standardSlice_analytic on_standardSlice standardSlice_energy)
open scoped Topology IntermediateField Differential Matrix.Norms.Frobenius
noncomputable section

/-- Keep the two logarithms tied to the actual minimum energy, so that the
spectral field also controls the Fisher distance. -/
theorem minimizing_spectral_energy :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∃ W : SpectralLogData (Coefficients p.1) (At p.1),
          W.w = ofReal _ h ∧ Transcendental (Coefficients p.1) W.w ∧
            IsAlgebraic (Coefficients p.1)⟮W.R⟯ W.w ∧
            GermJet.Rep (W.lX^2 + W.lY^2) (fun t => Stationarity.energy t p.2 (g (t,p.2)) / 2) := by
  obtain ⟨g,hg,h0,hn⟩ := NormalizedWitness.minimizing_spectral_energy
  refine ⟨g ∘ standardSlice,hg.comp (f := standardSlice) standardSlice_analytic,h0,?_⟩
  filter_upwards [on_standardSlice hn] with p hp he
  obtain ⟨min,hw,_,d,ew,_,ht,hr,logs⟩ := hp he
  simp only [SpectralEnergy.logEnergy_eq_frobenius] at min
  refine ⟨min,hw,d,ew,ht,hr,?_⟩
  have energy (t : ℝ) := standardSlice_energy (t,p.2)
  simp only [← energy]
  exact logs

/-- The minimizing coordinate of the actual matrix energy supplies spectral
logarithm data. It is transcendental over the algebraic endpoint germs, and
algebraic over the field obtained by adjoining the stationary log ratio. -/
theorem minimizing_spectral_data :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∃ W : SpectralLogData (Coefficients p.1) (At p.1),
          W.w = ofReal _ h ∧ Transcendental (Coefficients p.1) W.w ∧
            IsAlgebraic (Coefficients p.1)⟮W.R⟯ W.w := by
  obtain ⟨g,hg,h₀,hs⟩ := minimizing_spectral_energy
  refine ⟨g,hg,h₀,?_⟩
  filter_upwards [hs] with p hp he
  obtain ⟨hm,h,W,hw,ht,hr,_⟩ := hp he
  exact ⟨hm,h,W,hw,ht,hr⟩

/-- For the concrete family near (8,0), every finite tower of differential
extensions of ordinary transcendence degree at most one misses the germ of
the unique minimizing fiber coordinate even after algebraic extension.
The coefficient field already contains every algebraic germ over ℂ(t). -/
theorem rank_one_obstruction_over_algebraic_germs :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∀ F : IntermediateField (Coefficients p.1) (At p.1), RankOneTower F →
            Transcendental F (ofReal (fun t => g (t,p.2)) h) := by
  obtain ⟨g,ha,hg,hn⟩ := minimizing_spectral_data
  refine ⟨g,ha,hg,?_⟩
  filter_upwards [hn] with p hp he
  obtain ⟨hm,h,W,hw,base,_⟩ := hp he
  exact ⟨hm,h,fun _ tower => hw ▸ transcendental_over_rank_one_tower W base tower⟩

/-- No finite tower starting at the rational endpoint parameter, whose differential
steps each have ordinary transcendence degree at most one, contains the minimizing
germ even after an algebraic extension. The minimization is over the full real
fiber of the explicit diagonal-covariance Gaussian witness. -/
theorem rank_one_endpoint_obstruction :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
            Transcendental F (ofReal (fun t => g (t,p.2)) h) := by
  obtain ⟨g, ha, hg, hnear⟩ := rank_one_obstruction_over_algebraic_germs
  refine ⟨g,ha,hg,?_⟩
  filter_upwards [hnear] with p hp he
  obtain ⟨hm, h, ht⟩ := hp he
  exact ⟨hm, h, fun F tower => transcendental_of_closedStage
    (ht (closedStage F) tower.closedStage)⟩

end
end GaussianEndpoint
