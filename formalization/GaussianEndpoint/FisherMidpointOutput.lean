import GaussianEndpoint.FisherUniqueness
import GaussianEndpoint.OutputGermField

/-! A rank-one differential tower cannot represent the five observable
coordinates of a real Gaussian Fisher midpoint on the moving witness. -/
namespace GaussianEndpoint
open Filter MeromorphicGerm HorizontalMetric FisherDistance OutputGermField
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

/-- The real curve joins the witness endpoints and is a constant-speed
Fisher length minimizer. -/
def WitnessMinimizer (t e : ℝ) (C : GaussianCurve) : Prop :=
  ∃ ends : C.coordinates 0 = source ∧ C.coordinates 1 = target t 2 e e,
    IsMinimizer (⟨C,ends⟩ : GaussianCurve.Between source (target t 2 e e))

def FamilyGauge (C : ℝ → GaussianCurve) (s : ℝ → ℝ) (t : ℝ) : ℝ := (C t).horizontalGauge 0 0 (s t)

def FamilyLift (C : ℝ → GaussianCurve) (s : ℝ → ℝ) (t : ℝ) : SPDDistance.M :=
  (C t).matrixLift (fun _ => FamilyGauge C s t) (s t)

theorem familyLift_eq (C : ℝ → GaussianCurve) (s : ℝ → ℝ) (t : ℝ) :
    FamilyLift C s t = (C t).matrixLift ((C t).horizontalGauge 0 0) (s t) := by
  unfold FamilyLift FamilyGauge GaussianCurve.matrixLift
  rfl

def GaussianLiftValue {a : ℝ} (F : IntermediateField (RationalParameter a) (At a))
    (C : ℝ → GaussianCurve) (s : ℝ → ℝ) : Prop :=
  ∃ m : Midpoint.Coordinates F, m.p^2 + m.q^2 ≠ 0 ∧
    matrixValue a (FamilyLift C s) = m.liftOver (realValue a (FamilyGauge C s)) ∧
    algebraMap F (Value a) m.p = realValue a (fun t => (C t).p (s t))

theorem represented_family_lift {a : ℝ} {F : IntermediateField (RationalParameter a) (At a)}
    {C : ℝ → GaussianCurve} {s : ℝ → ℝ} (rep : RepresentedGaussian F C s) : GaussianLiftValue F C s := by
  obtain ⟨m,hl,hm,hp⟩ := gaussian_value rep
  exact ⟨m,hl,hm (FamilyGauge C s),hp⟩

abbrev GermFieldClass := (a : ℝ) → IntermediateField (RationalParameter a) (At a) → Prop

/-- The minimizing branch stays transcendental over the fields in the class. -/
def MinimizingGermObstruction (allowed : GermFieldClass) : Prop :=
  ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      (let E := fun k => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 k)‖^2/2
       (∀ k, E (g p) ≤ E k) ∧ (∀ k, E k = E (g p) ↔ k = g p)) ∧
      ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1, ∀ F : IntermediateField (RationalParameter p.1) (At p.1),
        allowed p.1 F → Transcendental F (ofReal _ h)

/-- The actual witness in a neighborhood admits no field representation of
all five midpoint mean/covariance functions. The choice of a minimizing
Gaussian curve is quantified separately at every parameter. -/
theorem fisher_midpoint_lift_of (allowed : GermFieldClass) (ob : MinimizingGermObstruction allowed) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ GaussianLiftValue F C (fun _ => 1/2) := by
  obtain ⟨g,hg,h0,hn⟩ := ob
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 0 < p.1 := continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [hn,hn.eventually_nhds,ha.eventually_nhds] with p hbase hnear hpos he F tower C hC rep
  obtain ⟨_,h,htrans⟩ := hbase he
  let w (t : ℝ) := g (t,p.2)
  let G (t : ℝ) := diagonalLift t 2 p.2 p.2 (w t)
  let s (_ : ℝ) : ℝ := 1/2
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have eqs : (fun t => (FamilyLift C s t)^2) =ᶠ[𝓝 p.1] G := by
    filter_upwards [sl.tendsto.eventually hnear,sl.tendsto.eventually hpos,hC] with t hn hp hm
    obtain ⟨ends,hmin⟩ := hm
    let P : GaussianCurve.Between source (target t 2 p.2 p.2) := ⟨C t,ends⟩
    have hh := (hn he).1
    have h₁ (k : ℝ) : SpectralEnergy.logEnergy (G t) ≤ SpectralEnergy.logEnergy (diagonalLift t 2 p.2 p.2 k) := by
      simpa only [G,w,SpectralEnergy.logEnergy_eq_frobenius] using hh.1 k
    have h₂ (k : ℝ) (hk : SpectralEnergy.logEnergy (diagonalLift t 2 p.2 p.2 k) = SpectralEnergy.logEnergy (G t)) :
        k = w t :=
      (hh.2 k).1 (by simpa only [G,w,SpectralEnergy.logEnergy_eq_frobenius] using hk)
    have heq := (minimizer_lift_eq hp (by norm_num) h₁ h₂ P hmin).1
    rw [familyLift_eq]
    exact (minimizer_midpoint_sq hp (by norm_num) P hmin).trans (congrArg (diagonalLift t 2 p.2 p.2) heq)
  obtain ⟨m,hl,hm,_⟩ := rep
  change matrixValue p.1 (FamilyLift C s) = m.liftOver (realValue p.1 (FamilyGauge C s)) at hm
  have sq : m.liftOver (realValue p.1 (FamilyGauge C s))^2 = (targetGerm p.2 F).liftOver (realValue p.1 w) := by
    calc
      _ = (matrixValue p.1 (FamilyLift C s))^2 := congrArg (fun x : Mat (Value p.1) => x^2) hm.symm
      _ = matrixValue p.1 (fun t => (FamilyLift C s t)^2) := by simp only [pow_two,matrixValue_mul]
      _ = matrixValue p.1 G := matrixValue_eq eqs
      _ = _ := target_value p.2 F w
  exact transcendental_realValue (f := w) (F := F) (htrans F tower)
    (Midpoint.endpoint_skew_algebraic _ _ _ _ hl (targetGerm_invertible p.2 F) sq)

theorem fisher_midpoint_output_of (allowed : GermFieldClass) (ob : MinimizingGermObstruction allowed) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), allowed p.1 F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ RepresentedGaussian F C (fun _ => 1/2) := by
  filter_upwards [fisher_midpoint_lift_of allowed ob] with p hp he F hF C hc rep
  exact hp he F hF C hc (represented_family_lift rep)

theorem rank_one_fisher_midpoint_output :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
      ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ RepresentedGaussian F C (fun _ => 1/2) :=
  fisher_midpoint_output_of (fun _ F => RankOneTower F) rank_one_endpoint_obstruction

end
end GaussianEndpoint
