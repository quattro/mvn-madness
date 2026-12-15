import GaussianEndpoint.MarginalMetric

/-! Full Gaussian curves in 2+n dimensions. Store the marginal in the
existing bivariate chart, together with the other means, cross covariance
and residual covariance block. Competitors need not have independent blocks. -/
namespace GaussianEndpoint.Marginal
open Matrix HorizontalMetric AffineFisher MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Index (n : ℕ) := Fin 2 ⊕ Fin n
abbrev Cross (n : ℕ) := Matrix (Fin 2) (Fin n) ℝ
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Joint (n : ℕ) := Point × (Fin n → ℝ) × Cross n × Square n
abbrev Big (n : ℕ) := Matrix (Index n) (Index n) ℝ

def product (n : ℕ) (x : Point) : Joint n := (x,0,0,1)

structure Curve (n : ℕ) where
  marginal : GaussianCurve
  tailMean : ℝ → Fin n → ℝ
  cross : ℝ → Cross n
  tailCov : ℝ → Square n
  meanC1 : ∀ i, ContDiff ℝ 1 (fun t ↦ tailMean t i)
  crossC1 : ∀ i j, ContDiff ℝ 1 (fun t ↦ cross t i j)
  covC1 : ∀ i j, ContDiff ℝ 1 (fun t ↦ tailCov t i j)
  positive : ∀ t, (fromBlocks (cov (marginal.coordinates t)) (cross t)
      (cross t)ᴴ (tailCov t)).PosDef

namespace Curve
variable {n : ℕ}

def coordinates (C : Curve n) (t : ℝ) : Joint n :=
  (C.marginal.coordinates t,C.tailMean t,C.cross t,C.tailCov t)

def covariance (C : Curve n) (t : ℝ) : Big n :=
  fromBlocks (cov (C.marginal.coordinates t)) (C.cross t) (C.cross t)ᴴ (C.tailCov t)

def meanVelocity (C : Curve n) (t : ℝ) : Index n → ℝ :=
  Sum.elim ![deriv C.marginal.u t,deriv C.marginal.v t]
    (fun i ↦ deriv (fun s ↦ C.tailMean s i) t)

def covVelocity (C : Curve n) (t : ℝ) : Big n :=
  fun i j ↦ deriv (fun s ↦ C.covariance s i j) t

def fisherSq (C : Curve n) (t : ℝ) : ℝ :=
  speedSq (C.covariance t)⁻¹ (C.meanVelocity t) (C.covVelocity t)

def length (C : Curve n) := ∫ t in (0:ℝ)..1, Real.sqrt (C.fisherSq t)

theorem smooth (C : Curve n) (i j : Index n) :
    ContDiff ℝ 1 (fun t ↦ C.covariance t i j) := by
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨a,b,c⟩ := C.marginal.smoothCov
    fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c
  · exact C.crossC1 i j
  · simpa [covariance] using C.crossC1 j i
  · exact C.covC1 i j

theorem continuous_speed (C : Curve n) : Continuous (fun s ↦ Real.sqrt (C.fisherSq s)) := by
  have hs : Continuous C.covariance := continuous_matrix fun i j ↦ (C.smooth i j).continuous
  have hb : Continuous C.covVelocity := continuous_matrix fun i j ↦ (C.smooth i j).continuous_deriv_one
  have hv : Continuous C.meanVelocity := by
    apply continuous_pi
    rintro (i|i)
    · fin_cases i
      · exact C.marginal.smoothMean.1.continuous_deriv_one
      · exact C.marginal.smoothMean.2.continuous_deriv_one
    · exact (C.meanC1 i).continuous_deriv_one
  have hi : Continuous (fun t ↦ (C.covariance t)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (continuousAt_matrix_inv (C.covariance t) (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (C.positive t).det_pos.ne')).comp hs.continuousAt
  exact ((hv.dotProduct (hi.matrix_mulVec hv)).add
    (((hi.mul hb).pow 2).matrix_trace.div_const 2)).sqrt

theorem sym_velocity (C : Curve n) (t : ℝ) : (C.covVelocity t).IsHermitian := by
  ext i j
  have e : (fun s ↦ C.covariance s j i) = fun s ↦ C.covariance s i j := by
    funext s
    have h : (C.covariance s)ᴴ = C.covariance s := (C.positive s).isHermitian
    simpa using congrFun (congrFun h i) j
  simp [covVelocity,e]

private theorem velocity_block (C : Curve n) (t : ℝ) :
    (C.covVelocity t).toBlocks₁₁ =
      sym2 (deriv C.marginal.a t) (deriv C.marginal.b t) (deriv C.marginal.c t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem projection (C : Curve n) (t : ℝ) : C.marginal.fisherSq t ≤ C.fisherSq t := by
  let B := C.covVelocity t
  have e : fromBlocks (sym2 (deriv C.marginal.a t) (deriv C.marginal.b t)
        (deriv C.marginal.c t)) B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ = B := by
    rw [← C.velocity_block t]
    exact fromBlocks_toBlocks B
  unfold fisherSq GaussianCurve.fisherSq
  rw [fisher_matrix, ← show _ = C.covVelocity t from e]
  apply marginal_le _ _ _ _ _ _ _ _ _ _ (C.positive t) (C.marginal.positive t) (C.marginal.inverse t)
  rw [e]
  exact C.sym_velocity t

theorem length_le (C : Curve n) : C.marginal.fisherLength ≤ C.length := by
  exact intervalIntegral.integral_mono_on zero_le_one
    (C.marginal.fisherSq_continuous.sqrt.intervalIntegrable _ _)
    (C.continuous_speed.intervalIntegrable _ _) (fun t _ ↦ Real.sqrt_le_sqrt (C.projection t))

def embed (n : ℕ) (C : GaussianCurve) : Curve n where
  marginal := C
  tailMean := fun _ ↦ 0
  cross := fun _ ↦ 0
  tailCov := fun _ ↦ 1
  meanC1 := fun _ ↦ contDiff_const
  crossC1 := fun _ _ ↦ contDiff_const
  covC1 := fun _ _ ↦ contDiff_const
  positive := fun t ↦ by
    rw [conjTranspose_zero]
    apply product_pos
    have inv := inv_eq_left_inv (C.inverse t)
    rw [← show _ = cov (C.coordinates t) from inv]
    exact (C.positive t).inv

theorem embed_speed (n : ℕ) (C : GaussianCurve) (t : ℝ) :
    (embed n C).fisherSq t = C.fisherSq t := by
  let Q := sym2 (C.p t) (C.q t) (C.r t)
  have inv : ((embed n C).covariance t)⁻¹ = fromBlocks Q 0 0 1 := by
    apply inv_eq_right_inv
    simp [covariance, embed, fromBlocks_multiply, Q, cov, GaussianCurve.coordinates, C.inverse t,
      fromBlocks_one]
  have vel : (embed n C).covVelocity t =
      fromBlocks (sym2 (deriv C.a t) (deriv C.b t) (deriv C.c t)) 0 0 0 := by
    ext (i|i) (j|j)
    · fin_cases i <;> fin_cases j <;> rfl
    all_goals simp [covVelocity,covariance,embed]
  have mean : (embed n C).meanVelocity t = Sum.elim ![deriv C.u t,deriv C.v t] 0 := by
    ext (i|i) <;> simp [meanVelocity,embed]
  unfold fisherSq GaussianCurve.fisherSq
  rw [inv,vel,mean,product_speed,fisher_matrix]
  rfl

theorem embed_length (n : ℕ) (C : GaussianCurve) : (embed n C).length = C.fisherLength :=
  intervalIntegral.integral_congr (fun s _ ↦ congrArg Real.sqrt (embed_speed n C s))

end Curve

end
end GaussianEndpoint.Marginal
