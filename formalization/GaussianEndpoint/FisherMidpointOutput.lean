import GaussianEndpoint.FisherUniqueness
import GaussianEndpoint.OutputGermField

/-! Representing Gaussian path coordinates in a field of germs gives
a lift whose skew coordinate can vary without any regularity assumption. -/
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

end
end GaussianEndpoint
