import GaussianEndpoint.NormalizedGerms
import GaussianEndpoint.NormalizedRatio
import GaussianEndpoint.InverseTower
import GaussianEndpoint.EndpointOrder

/-! The obstruction and exact differential order of the minimizing coordinate
on the normalized four-parameter bivariate endpoint family. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter IntermediateField MeromorphicGerm SpectralEnergy
open scoped Topology IntermediateField Differential
noncomputable section

private theorem envelope_at_min {p : Params} (w : ℝ) (b : 0 < p.2.1) (ab : p.2.1 < p.1)
    (huv : positiveMeans p) (reg : ∀ k, 2 < low p k ∧ low p k < 3 ∧ 3 < high p k)
    (min : ∀ k, logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w) ≤
      logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 k)) :
    NormalizedRatio.Envelope p w (Stationarity.spectralLog (high p w) / Stationarity.spectralLog (low p w)) := by
  have eq (k : ℝ) := logEnergy_eq (b.trans ab) b (reg k).1 ((reg k).2.1.trans (reg k).2.2)
  have least (k : ℝ) : E p w ≤ E p k := (eq w) ▸ (eq k) ▸ min k
  have h : IsLocalMin (E p) w := Eventually.of_forall least
  exact NormalizedRatio.envelope_of_critical b ab huv (reg w).1 ((reg w).2.1.trans (reg w).2.2) h.deriv_eq_zero

set_option maxHeartbeats 1500000 in
theorem minimizing_spectral_data :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
      ∀ᶠ p in 𝓝 base, positiveMeans p →
        (let M := fun w => logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w)
         (∀ w, M (g p) ≤ M w) ∧ (∀ w, M w = M (g p) ↔ w = g p)) ∧
        ∃ hw : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
        ∃ d : SpectralLogData (Coefficients p.1) (At p.1),
          d.w = ofReal _ hw ∧ Transcendental (Coefficients p.1) d.w ∧
            IsAlgebraic (Coefficients p.1)⟮d.R⟯ d.w := by
  obtain ⟨g,hg,h0,hn⟩ := minimizing_log_data
  refine ⟨g,hg,h0,?_⟩
  have hb : ∀ᶠ p : Params in 𝓝 base, 0 < p.2.1 :=
    continuousAt_const.eventually_lt (by fun_prop) (by norm_num)
  have hab : ∀ᶠ p : Params in 𝓝 base, p.2.1 < p.1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num)
  have H := hb.and (hab.and (regular.and (hn.and NormalizedRatio.nearby_ratio_separation)))
  filter_upwards [H.eventually_nhds] with p nh huv
  obtain ⟨b,ab,_,d,_⟩ := nh.self_of_nhds
  obtain ⟨min,hw,hr,data,ew,er,ht⟩ := d huv
  refine ⟨min,hw,data,ew,ht,?_⟩
  rw [ew,er]
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have h := sl.tendsto.eventually nh
  have sep : ∀ᶠ t in 𝓝 p.1, NormalizedRatio.Separated (t,p.2) := h.mono fun _ z => z.2.2.2.2 huv
  have env : ∀ᶠ t in 𝓝 p.1, NormalizedRatio.Envelope (t,p.2) (g (t,p.2)) (ratio g (t,p.2)) := by
    filter_upwards [h] with t hz
    obtain ⟨b,ab,reg,m,_⟩ := hz
    exact envelope_at_min (p := (t,p.2)) _ b ab huv reg (m huv).1.1
  exact NormalizedRatio.ratio_recovers_germ (b.trans ab) b hw hr sep env
    (mem_adjoin_simple_self (Coefficients p.1) (ofReal _ hr))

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
