import GaussianEndpoint.NormalizedPaths
import GaussianEndpoint.NormalizedTargetGerm

/-! From a transcendental minimizing skew to the observable Fisher coordinates
for independently varying normalized endpoints. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter MeromorphicGerm HorizontalMetric FisherDistance OutputGermField Stationarity
open scoped Topology
noncomputable section

def GermObstruction (allowed : GermFieldClass) : Prop :=
  ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
    ∀ᶠ p in 𝓝 base, positiveMeans p → uniquelyMinimizes p (g p) ∧
      ∃ hw : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
        ∀ F : IntermediateField (RationalParameter p.1) (At p.1),
          allowed p.1 F → Transcendental F (ofReal _ hw)

/-- A candidate midpoint determines the minimizing gauge by the matrix-square equation. -/
theorem midpoint_lifts_of (allowed : GermFieldClass) (ob : GermObstruction allowed) :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (C t)) →
      ¬ GaussianLiftValue F C (fun _ => 1/2) := by
  obtain ⟨g,_,_,hn⟩ := ob
  filter_upwards [hn,hn.eventually_nhds,positive_variances.eventually_nhds] with p hp hnear hpos huv F hF C hC rep
  obtain ⟨_,hw,htrans⟩ := hp huv
  let w (t : ℝ) := g (t,p.2)
  let G (t : ℝ) := endpoint (t,p.2) (w t)
  let s (_ : ℝ) := (1/2:ℝ)
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have eqs : (fun t => (FamilyLift C s t)^2) =ᶠ[𝓝 p.1] G := by
    filter_upwards [sl.tendsto.eventually hnear,sl.tendsto.eventually hpos,hC] with t hm ht hc
    obtain ⟨power,_⟩ := path_values (p := (t,p.2)) (w := g (t,p.2)) ht.1 ht.2 hc ((hm huv).1)
    rw [familyLift_eq, power _ (by norm_num [s])]
    exact SPDDistance.powerPath_half_sq (diagonalLift_posDef _ _ _ _ _ ht.1 ht.2)
  obtain ⟨m,hl,hm,_⟩ := rep
  change matrixValue p.1 (FamilyLift C s) = m.liftOver (realValue p.1 (FamilyGauge C s)) at hm
  have sq : m.liftOver (realValue p.1 (FamilyGauge C s))^2 =
      (targetCoordinates p.2.1 p.2.2.1 p.2.2.2 F).liftOver (realValue p.1 w) := by
    calc
      _ = (matrixValue p.1 (FamilyLift C s))^2 := congrArg (fun x : Mat (Value p.1) => x^2) hm.symm
      _ = matrixValue p.1 (fun t => (FamilyLift C s t)^2) := by simp only [pow_two,matrixValue_mul]
      _ = matrixValue p.1 G := matrixValue_eq eqs
      _ = _ := NormalizedWitness.target_value p.2.1 p.2.2.1 p.2.2.2 F w
  exact transcendental_realValue (F := F) (f := w) (htrans F hF)
    (Midpoint.endpoint_skew_algebraic _ _ _ _ hl (targetCoordinates_invertible (hpos.self_of_nhds.2.ne') p.2.2.1 p.2.2.2 F) sq)

/-- The real path values at s and 2s force the skew to satisfy the nonzero
commutator polynomial. This applies to every minimizing path. -/
theorem two_lifts_of (allowed : GermFieldClass) (ob : GermObstruction allowed) :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ (C : ℝ → GaussianCurve) (s : ℝ → ℝ), (∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (GaussianLiftValue F C s ∧ GaussianLiftValue F C (fun t => 2*s t)) := by
  obtain ⟨g,hg,h0,hn⟩ := ob
  have hN := noncommuting_trial hg.continuousAt h0
  filter_upwards [hn,hn.eventually_nhds,positive_variances.eventually_nhds,hN.eventually_nhds]
    with p hp hnear hpos htrial huv F hF C s hC hs rep
  obtain ⟨_,hw,htrans⟩ := hp huv
  let w (t : ℝ) := g (t,p.2)
  let G (t : ℝ) := endpoint (t,p.2) (w t)
  let J (t : ℝ) := endpoint (t,p.2) 1
  let H := FamilyLift C s
  let H₂ := FamilyLift C (fun t => 2*s t)
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have rows : ∀ᶠ t in 𝓝 p.1, H t ^ 2 = H₂ t ∧ Commute (H t) (G t) ∧ ¬ Commute (H t) (J t) := by
    filter_upwards [sl.tendsto.eventually hnear,sl.tendsto.eventually hpos,sl.tendsto.eventually htrial,hC,hs]
      with t hm ht hN hc hst
    obtain ⟨power,_⟩ := path_values (p := (t,p.2)) (w := g (t,p.2)) ht.1 ht.2 hc ((hm huv).1)
    have h₁ : H t = SPDDistance.powerPath (G t) (s t) :=
      (familyLift_eq C s t).trans (power _ ⟨hst.1.le,by linarith [hst.1,hst.2]⟩)
    have h₂ : H₂ t = SPDDistance.powerPath (G t) (2*s t) :=
      (familyLift_eq C _ t).trans (power _ ⟨by linarith [hst.1],hst.2⟩)
    rw [h₁,h₂]
    have hG := diagonalLift_posDef t p.2.1 p.2.2.1 p.2.2.2 (w t) ht.1 ht.2
    exact ⟨SPDDistance.powerPath_double hG _, (SPDDistance.commute_power_iff hG hst.1).2 (Commute.refl _),hN _ hst.1⟩
  exact sampled_gauge_transcendence (C := C) (s := s)
    (transcendental_realValue (F := F) (f := w) (htrans F hF))
    (targetCoordinates p.2.1 p.2.2.1 p.2.2.2 F) G J _ (NormalizedWitness.target_value p.2.1 p.2.2.1 p.2.2.2 F w)
    (NormalizedWitness.target_value p.2.1 p.2.2.1 p.2.2.2 F (fun _ => 1)) rows rep

/-- The two absolute evaluation distances fit inside every minimizing path
throughout one four-dimensional neighborhood. -/
theorem absolute_lifts_of (allowed : GermFieldClass) (ob : GermObstruction allowed) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∀ (C : ℝ → GaussianCurve), (∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (C t)) →
      (∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength) ∧
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
        ¬ (GaussianLiftValue F C (fun t => d/(C t).fisherLength) ∧
          GaussianLiftValue F C (fun t => 2*d/(C t).fisherLength)) := by
  have obs := two_lifts_of allowed ob
  obtain ⟨g,hg,h0,hn⟩ := ob
  let y (p : Params) := spectralLog (low p (g p))
  let d := y base/4
  have cy : ContinuousAt y base := (logs_on_branch hg h0).2.continuousAt
  have y0 : 0 < y base := spectralLog_pos (regular.self_of_nhds _).1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hy : ∀ᶠ p in 𝓝 base, 2*d < y p := continuousAt_const.eventually_lt cy (by dsimp [d]; linarith)
  refine ⟨d,hd,?_⟩
  filter_upwards [obs,hn.eventually_nhds,positive_variances.eventually_nhds,hy.eventually_nhds,regular.eventually_nhds]
    with p hobs hm hpos hy reg huv C hC
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have lower : ∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength := by
    filter_upwards [sl.tendsto.eventually hm, sl.tendsto.eventually hpos, sl.tendsto.eventually hy,
      sl.tendsto.eventually reg,hC] with t hmt ht hy' hreg hc
    obtain ⟨_,hlen⟩ := path_values (p := (t,p.2)) (w := g (t,p.2)) ht.1 ht.2 hc ((hmt huv).1)
    obtain ⟨hy₂,hy₃,hx₃⟩ := hreg (g (t,p.2))
    rw [hlen,SPDDistance.radius,endpoint,logEnergy_eq (p := (t,p.2)) ht.1 ht.2 hy₂ (hy₃.trans hx₃)]
    apply lt_of_lt_of_le hy'
    dsimp only [y,E]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨lower,?_⟩
  intro F hF
  let s (t : ℝ) := d/(C t).fisherLength
  have hs : ∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1 := by
    filter_upwards [lower] with t ht
    have hl : 0 < (C t).fisherLength := by linarith
    refine ⟨div_pos hd hl,?_⟩
    change 2*(d/(C t).fisherLength) ≤ 1
    rw [← mul_div_assoc,div_le_iff₀ hl,one_mul]
    exact ht.le
  simpa only [s,mul_div_assoc] using (hobs huv F hF C s hC hs)

end
end GaussianEndpoint.NormalizedWitness
