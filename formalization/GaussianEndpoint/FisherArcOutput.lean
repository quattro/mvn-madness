import GaussianEndpoint.FisherMidpointOutput
import GaussianEndpoint.ArcPower

/-! The square identity and a noncommuting trial recover the endpoint
skew from two sampled Gaussian lifts. -/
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

/-- The time may depend arbitrarily on the endpoint. The two lifts
cannot both be represented over a field missing the minimizing skew. -/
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

end
end GaussianEndpoint
