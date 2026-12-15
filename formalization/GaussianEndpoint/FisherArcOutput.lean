import GaussianEndpoint.FisherMidpointOutput
import GaussianEndpoint.ArcPower

/-! Two real samples of a minimizing path, including samples at a prescribed
absolute distance and twice that distance. -/
namespace GaussianEndpoint
open Filter MeromorphicGerm HorizontalMetric FisherDistance OutputGermField
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

private theorem matrixValue_commute {a : ℝ} {A B : ℝ → SPDDistance.M}
    (h : ∀ᶠ t in 𝓝 a, Commute (A t) (B t)) : Commute (matrixValue a A) (matrixValue a B) := by
  change _ * _ = _ * _
  rw [← matrixValue_mul,← matrixValue_mul]
  exact matrixValue_eq (h.mono fun t ht => ht.eq)

private theorem matrixValue_not_commute {a : ℝ} {A B : ℝ → SPDDistance.M}
    (h : ∀ᶠ t in 𝓝 a, ¬ Commute (A t) (B t)) : ¬ Commute (matrixValue a A) (matrixValue a B) := by
  intro hc
  have eq := hc.eq
  rw [← matrixValue_mul,← matrixValue_mul] at eq
  let l : Filter ℝ := (pointFilter a : Ultrafilter ℝ)
  have ent (i j : Fin 5) : ∀ᶠ t in l, (A t*B t) i j = (B t*A t) i j :=
    (Germ.coe_eq.mp (congrFun (congrFun eq i) j)).mono fun _ ht => Complex.ofReal_injective ht
  have all : ∀ᶠ t in l, ∀ i j, (A t*B t) i j = (B t*A t) i j :=
    eventually_all.2 fun i => eventually_all.2 (ent i)
  obtain ⟨t,hn,he⟩ := ((h.filter_mono ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)).and all).exists
  exact hn (Matrix.ext (he · ·))

private theorem witness_path_values {t e w : ℝ} (ht : 0 < t) {C : GaussianCurve} (hm : WitnessMinimizer t e C)
    (hmin : let E (k : ℝ) := ‖cfc Real.log (diagonalLift t 2 e e k)‖^2/2
      (∀ k, E w ≤ E k) ∧ (∀ k, E k = E w ↔ k = w)) :
    (∀ s ∈ Set.Icc 0 1, C.matrixLift (C.horizontalGauge 0 0) s = SPDDistance.powerPath (diagonalLift t 2 e e w) s) ∧
    C.fisherLength = SPDDistance.radius (diagonalLift t 2 e e w) := by
  obtain ⟨ends,hC⟩ := hm
  let P : GaussianCurve.Between source (target t 2 e e) := ⟨C,ends⟩
  have h₁ (k : ℝ) : SpectralEnergy.logEnergy (diagonalLift t 2 e e w) ≤ SpectralEnergy.logEnergy (diagonalLift t 2 e e k) := by
    simpa only [SpectralEnergy.logEnergy_eq_frobenius] using hmin.1 k
  have h₂ (k : ℝ) (hk : SpectralEnergy.logEnergy (diagonalLift t 2 e e k) = SpectralEnergy.logEnergy (diagonalLift t 2 e e w)) :
      k = w := (hmin.2 k).1 (by simpa only [SpectralEnergy.logEnergy_eq_frobenius] using hk)
  refine ⟨(minimizer_lift_eq ht (by norm_num) h₁ h₂ P hC).2,?_⟩
  have hR (k : ℝ) : SPDDistance.radius (diagonalLift t 2 e e w) ≤ SPDDistance.radius (diagonalLift t 2 e e k) :=
    Real.sqrt_le_sqrt (by linarith [h₁ k])
  obtain ⟨_,Q,_,_,_,hl,hq⟩ := minimizing_power ht (by norm_num) hR
  exact (le_antisymm (hC.1 Q) (hq P)).trans hl

/-- The five real Gaussian coordinates at two times s and 2s cannot all be
represented by a single rank-one tower. The chosen times may depend arbitrarily
on the endpoint. -/
theorem sampled_gauge_transcendence {a : ℝ} {F : IntermediateField (RationalParameter a) (At a)}
    {C : ℝ → GaussianCurve} {s w : ℝ → ℝ} (hw : Transcendental F (realValue a w))
    (T : Midpoint.Coordinates F) (G J : ℝ → SPDDistance.M) (z : Value a)
    (hG : matrixValue a G = T.liftOver (realValue a w)) (hJ : matrixValue a J = T.liftOver z)
    (rows : ∀ᶠ t in 𝓝 a, FamilyLift C s t ^ 2 = FamilyLift C (fun t => 2*s t) t ∧
      Commute (FamilyLift C s t) (G t) ∧ ¬ Commute (FamilyLift C s t) (J t))
    (rep : GaussianLiftValue F C s ∧ GaussianLiftValue F C (fun t => 2*s t)) : False := by
  let H := FamilyLift C s
  let H₂ := FamilyLift C (fun t => 2*s t)
  obtain ⟨m,hl,hm,_⟩ := rep.1
  obtain ⟨m₂,_,hm₂,_⟩ := rep.2
  have hSq : (matrixValue a H)^2 = matrixValue a H₂ := by
    calc
      _ = matrixValue a (fun t => H t ^ 2) := by simp only [pow_two,matrixValue_mul]
      _ = _ := matrixValue_eq (A := fun t => H t^2) (B := H₂) (rows.mono fun t ht => ht.1)
  have hentry := congrFun (congrFun hSq 0) 0
  change (matrixValue a (FamilyLift C s)^2) 0 0 = (matrixValue a (FamilyLift C (fun t => 2*s t))) 0 0 at hentry
  rw [hm,hm₂] at hentry
  simp only [Midpoint.Coordinates.liftOver,Midpoint.first_row,Matrix.cons_val_zero] at hentry
  have hc := matrixValue_commute (A := H) (B := G) (rows.mono fun t ht => ht.2.1)
  have hz := matrixValue_not_commute (A := H) (B := J) (rows.mono fun t ht => ht.2.2)
  change Commute (matrixValue a (FamilyLift C s)) (matrixValue a G) at hc
  change ¬ Commute (matrixValue a (FamilyLift C s)) (matrixValue a J) at hz
  rw [hm,hG] at hc
  rw [hm,hJ] at hz
  exact hw (ArcLength.skew_algebraic_of_two_samples _ _ _ _ _ _ hl hentry hc hz)

theorem two_fisher_lifts_of (allowed : GermFieldClass) (ob : MinimizingGermObstruction allowed) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ (C : ℝ → GaussianCurve) (s : ℝ → ℝ), (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (GaussianLiftValue F C s ∧ GaussianLiftValue F C (fun t => 2*s t)) := by
  obtain ⟨g,hg,h0,hn⟩ := ob
  have ntrial := SPDDistance.eventually_witness_noncommuting hg.continuousAt h0
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 0 < p.1 := continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [hn,hn.eventually_nhds,ha.eventually_nhds,ntrial.eventually_nhds]
    with p hbase hnear hpos htrial he F tower C s hC hs rep
  obtain ⟨_,h,htrans⟩ := hbase he
  let w (t : ℝ) := g (t,p.2)
  let G (t : ℝ) := diagonalLift t 2 p.2 p.2 (w t)
  let J (t : ℝ) := diagonalLift t 2 p.2 p.2 1
  let H := FamilyLift C s
  let H₂ := FamilyLift C (fun t => 2*s t)
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have rows : ∀ᶠ t in 𝓝 p.1, H t ^ 2 = H₂ t ∧ Commute (H t) (G t) ∧ ¬ Commute (H t) (J t) := by
    filter_upwards [sl.tendsto.eventually hnear,sl.tendsto.eventually hpos,sl.tendsto.eventually htrial,hC,hs]
      with t hn ht htN hmt hst
    obtain ⟨hpow,_⟩ := witness_path_values ht hmt ((hn he).1)
    have hs' : H t = SPDDistance.powerPath (G t) (s t) :=
      (familyLift_eq C s t).trans (hpow _ ⟨hst.1.le,by linarith [hst.1,hst.2]⟩)
    have hs₂ : H₂ t = SPDDistance.powerPath (G t) (2*s t) :=
      (familyLift_eq C (fun t => 2*s t) t).trans (hpow _ ⟨by linarith [hst.1],hst.2⟩)
    rw [hs',hs₂]
    have hG := diagonalLift_posDef t 2 p.2 p.2 (w t) ht (by norm_num)
    exact ⟨SPDDistance.powerPath_double hG _, (SPDDistance.commute_power_iff hG hst.1).2 (Commute.refl _),
      htN _ hst.1⟩
  exact sampled_gauge_transcendence (C := C) (s := s)
    (transcendental_realValue (F := F) (f := w) (htrans F tower))
    (targetGerm p.2 F) G J _ (target_value _ _ _) (target_value _ _ _) rows rep

theorem two_fisher_samples_of (allowed : GermFieldClass) (ob : MinimizingGermObstruction allowed) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ (C : ℝ → GaussianCurve) (s : ℝ → ℝ), (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (RepresentedGaussian F C s ∧ RepresentedGaussian F C (fun t => 2*s t)) := by
  filter_upwards [two_fisher_lifts_of allowed ob] with p hp he F hF C s hc hs rep
  exact hp he F hF C s hc hs ⟨represented_family_lift rep.1,represented_family_lift rep.2⟩

/-- There is a fixed positive absolute arc length d such that both d and 2d
occur before the target throughout the witness neighborhood. A finite rank-one
differential tower cannot supply both real Gaussian samples. -/
theorem absolute_fisher_lifts_of (allowed : GermFieldClass) (ob : MinimizingGermObstruction allowed) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength) ∧
      ¬ (GaussianLiftValue F C (fun t => d/(C t).fisherLength) ∧
        GaussianLiftValue F C (fun t => (2*d)/(C t).fisherLength)) := by
  have noSamples := two_fisher_lifts_of allowed ob
  obtain ⟨g,hg,h0,hn⟩ := ob
  let y (p : ℝ × ℝ) := Stationarity.spectralLog (Stationarity.lowRoot p.1 p.2 (g p))
  let d := y (8,0) / 4
  have cy : ContinuousAt y (8,0) := (Stationarity.logs_on_branch_contDiff hg h0).2.continuousAt
  have y0 : 0 < y (8,0) := by
    apply Stationarity.spectralLog_pos
    rw [h0,(Stationarity.base_roots 0).2]
    norm_num
  have hd : 0 < d := by dsimp [d]; positivity
  have hy : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 2*d < y p :=
    continuousAt_const.eventually_lt cy (by dsimp [d]; linarith)
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 0 < p.1 := continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  refine ⟨d,hd,?_⟩
  filter_upwards [noSamples,hn.eventually_nhds,hy.eventually_nhds,ha.eventually_nhds,
    SpectralEnergy.eventually_witness_energy.eventually_nhds] with p obs hn hy ha hE he F hF C hC
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have lower : ∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength := by
    filter_upwards [sl.tendsto.eventually hn,sl.tendsto.eventually hy,sl.tendsto.eventually ha,
      sl.tendsto.eventually hE,hC] with t ht hy' ha' hE' hm
    obtain ⟨_,hle⟩ := witness_path_values ha' hm ((ht he).1)
    rw [hle,SPDDistance.radius,hE']
    apply lt_of_lt_of_le hy'
    dsimp [y,Stationarity.energy]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨lower,?_⟩
  let s (t : ℝ) := d/(C t).fisherLength
  have hs : ∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1 := by
    apply lower.mono
    intro t ht
    have hl : 0 < (C t).fisherLength := by linarith
    refine ⟨div_pos hd hl,?_⟩
    change 2*(d/(C t).fisherLength) ≤ 1
    rw [← mul_div_assoc,div_le_iff₀ hl,one_mul]
    exact ht.le
  have h := obs he F hF C s hC hs
  simpa only [s,mul_div_assoc] using h

theorem absolute_fisher_samples_of (allowed : GermFieldClass) (ob : MinimizingGermObstruction allowed) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength) ∧
      ¬ (RepresentedGaussian F C (fun t => d/(C t).fisherLength) ∧
        RepresentedGaussian F C (fun t => (2*d)/(C t).fisherLength)) := by
  obtain ⟨d,hd,he⟩ := absolute_fisher_lifts_of allowed ob
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with p hp heps F hF C hc
  obtain ⟨hlen,no⟩ := hp heps F hF C hc
  exact ⟨hlen,fun rep => no ⟨represented_family_lift rep.1,represented_family_lift rep.2⟩⟩

theorem rank_one_two_fisher_samples :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
      ∀ (C : ℝ → GaussianCurve) (s : ℝ → ℝ), (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (RepresentedGaussian F C s ∧ RepresentedGaussian F C (fun t => 2*s t)) :=
  two_fisher_samples_of (fun _ F => RankOneTower F) rank_one_endpoint_obstruction

theorem rank_one_absolute_fisher_samples :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength) ∧
      ¬ (RepresentedGaussian F C (fun t => d/(C t).fisherLength) ∧
        RepresentedGaussian F C (fun t => (2*d)/(C t).fisherLength)) :=
  absolute_fisher_samples_of (fun _ F => RankOneTower F) rank_one_endpoint_obstruction

end
end GaussianEndpoint
