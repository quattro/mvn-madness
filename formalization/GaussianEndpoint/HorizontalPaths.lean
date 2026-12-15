import GaussianEndpoint.HorizontalMetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiation of the bivariate lift and horizontal lifting of Gaussian paths. -/
namespace GaussianEndpoint.HorizontalMetric

open Matrix Filter MeasureTheory
open scoped Topology Interval
noncomputable section

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Entrywise ordinary differentiation of a real matrix curve. -/
def HasMatrixVelocity {n : ℕ} (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => F s i j) (A i j) t

private theorem velocity_mul {n : ℕ} {F G : ℝ → Mat n} {A B : Mat n} {t : ℝ}
    (hF : HasMatrixVelocity F A t) (hG : HasMatrixVelocity G B t) :
    HasMatrixVelocity (fun s => F s * G s) (A*G t + F t*B) t := by
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hF i k).mul (hG k j))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using h

private theorem velocity_sym2 {a b c : ℝ → ℝ} {i j k t : ℝ} (ha : HasDerivAt a i t)
    (hb : HasDerivAt b j t) (hc : HasDerivAt c k t) :
    HasMatrixVelocity (fun s => sym2 (a s) (b s) (c s)) (sym2 i j k) t := by
  intro x y
  fin_cases x <;> fin_cases y <;> first | exact ha | exact hb | exact hc

private theorem velocity_factor {u v w : ℝ → ℝ} {h z dw t : ℝ} (hu : HasDerivAt u h t)
    (hv : HasDerivAt v z t) (hw : HasDerivAt w dw t) :
    HasMatrixVelocity (fun s => liftFactor (u s) (v s) (w s)) (factorVelocity (u t) (v t) h z dw) t := by
  have hU : HasDerivAt (fun s => -(u s ^ 2) / 2) (-u t*h) t :=
    ((hu.pow 2).neg.div_const 2).congr_deriv (by ring)
  have hV : HasDerivAt (fun s => -(v s ^ 2) / 2) (-v t*z) t :=
    ((hv.pow 2).neg.div_const 2).congr_deriv (by ring)
  have hl := hw.sub ((hu.mul hv).div_const 2)
  have hr := hw.neg.sub ((hu.mul hv).div_const 2)
  intro x y
  fin_cases x <;> fin_cases y <;> first
    | exact hasDerivAt_const t _
    | exact hu
    | exact hv
    | exact hU
    | exact hV
    | exact hu.neg
    | exact hv.neg
    | exact hl.congr_deriv (by simp [factorVelocity]; ring)
    | exact hr.congr_deriv (by simp [factorVelocity]; ring)

private theorem precision_velocity {P S : ℝ → Mat 2} {A B : Mat 2} {t : ℝ}
    (hP : HasMatrixVelocity P A t) (hS : HasMatrixVelocity S B t)
    (hInv : ∀ᶠ s in 𝓝 t, S s * P s = 1) :
    A = -(P t * B * P t) := by
  have hprod := velocity_mul hS hP
  have hzero : B * P t + S t * A = 0 := by
    ext i j
    apply (hprod i j).unique
    apply (hasDerivAt_const t ((1 : Mat 2) i j)).congr_of_eventuallyEq
    exact hInv.mono (fun _ hh => congrFun (congrFun hh i) j)
  have hSP := mul_eq_one_comm.mp hInv.self_of_nhds
  have h := congrArg (P t * ·) hzero
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSP, one_mul, Matrix.mul_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem velocity_blocks {p q r a b c : ℝ → ℝ} {t i j k : ℝ}
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t) (hr : DifferentiableAt ℝ r t)
    (ha : HasDerivAt a i t) (hb : HasDerivAt b j t) (hc : HasDerivAt c k t)
    (hInv : ∀ᶠ s in 𝓝 t, sym2 (a s) (b s) (c s) * sym2 (p s) (q s) (r s) = 1) :
    HasMatrixVelocity (fun s => liftBlocks (p s) (q s) (r s) (a s) (b s) (c s))
      (blockVelocity (p t) (q t) (r t) i j k) t := by
  have hi := precision_velocity (velocity_sym2 hp.hasDerivAt hq.hasDerivAt hr.hasDerivAt)
    (velocity_sym2 ha hb hc) hInv
  have hP (x y : Fin 2) := congrFun (congrFun hi x) y
  intro x y
  fin_cases x <;> fin_cases y <;> first
    | exact hasDerivAt_const t _
    | exact ha
    | exact hb
    | exact hc
    | exact hp.hasDerivAt.congr_deriv (hP 0 0)
    | exact hq.hasDerivAt.congr_deriv (hP 0 1)
    | exact hq.hasDerivAt.congr_deriv (hP 1 0)
    | exact hr.hasDerivAt.congr_deriv (hP 1 1)

/-- The tangent used in the metric decomposition is the actual derivative of the lift, for
every differentiable Gaussian curve and every differentiable skew curve. -/
theorem lift_hasMatrixVelocity {p q r a b c u v w : ℝ → ℝ} {t h z dw i j k : ℝ}
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t) (hr : DifferentiableAt ℝ r t)
    (ha : HasDerivAt a i t) (hb : HasDerivAt b j t) (hc : HasDerivAt c k t)
    (hu : HasDerivAt u h t) (hv : HasDerivAt v z t) (hw : HasDerivAt w dw t)
    (hInv : ∀ᶠ s in 𝓝 t, sym2 (a s) (b s) (c s) * sym2 (p s) (q s) (r s) = 1) :
    HasMatrixVelocity (fun s => lift (p s) (q s) (r s) (a s) (b s) (c s) (u s) (v s) (w s))
      (liftVelocity (p t) (q t) (r t) (a t) (b t) (c t) (u t) (v t) (w t) h z dw i j k) t := by
  have hL := velocity_factor hu hv hw
  have hD := velocity_blocks hp hq hr ha hb hc hInv
  have hLt : HasMatrixVelocity (fun s => (liftFactor (u s) (v s) (w s)).transpose)
      (factorVelocity (u t) (v t) h z dw).transpose t := fun x y => hL y x
  have hprod := velocity_mul (velocity_mul hL hD) hLt
  simpa only [lift, liftVelocity, Matrix.add_mul] using hprod

/-- A Gaussian path in mean, covariance, and precision entries. Covariance and precision
are pointwise inverses. The precision is positive definite everywhere. -/
structure GaussianCurve where
  u : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  r : ℝ → ℝ
  smoothMean : ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v
  smoothCov : ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 1 c
  smoothPrec : ContDiff ℝ 1 p ∧ ContDiff ℝ 1 q ∧ ContDiff ℝ 1 r
  inverse : ∀ s, sym2 (a s) (b s) (c s) * sym2 (p s) (q s) (r s) = 1
  positive : ∀ s, (sym2 (p s) (q s) (r s)).PosDef

namespace GaussianCurve

def matrixLift (C : GaussianCurve) (w : ℝ → ℝ) (s : ℝ) : Mat 5 :=
  lift (C.p s) (C.q s) (C.r s) (C.a s) (C.b s) (C.c s) (C.u s) (C.v s) (w s)

def matrixDerivative (F : ℝ → Mat 5) (s : ℝ) : Mat 5 := fun i j => deriv (fun s => F s i j) s

def fisherSq (C : GaussianCurve) (s : ℝ) : ℝ :=
  fisherSpeedSq (C.p s) (C.q s) (C.r s) (deriv C.u s) (deriv C.v s) (deriv C.a s)
    (deriv C.b s) (deriv C.c s)

def liftedSq (C : GaussianCurve) (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  traceSpeedSq (C.matrixLift w s) (matrixDerivative (C.matrixLift w) s)

/-- Trace and Fisher speeds calculated from the actual derivatives of a path. -/
theorem path_decomposition (C : GaussianCurve) {w : ℝ → ℝ} {s : ℝ} (hw : DifferentiableAt ℝ w s) :
    C.liftedSq w s = C.fisherSq s + (C.p s*C.r s-(C.q s)^2) *
      (verticalSpeed (C.u s) (C.v s) (deriv C.u s) (deriv C.v s) (deriv w s))^2 := by
  have hV := lift_hasMatrixVelocity ((C.smoothPrec.1.differentiable (by simp)) s)
    ((C.smoothPrec.2.1.differentiable (by simp)) s) ((C.smoothPrec.2.2.differentiable (by simp)) s)
    ((C.smoothCov.1.differentiable (by simp)) s).hasDerivAt
    ((C.smoothCov.2.1.differentiable (by simp)) s).hasDerivAt ((C.smoothCov.2.2.differentiable (by simp)) s).hasDerivAt
    ((C.smoothMean.1.differentiable (by simp)) s).hasDerivAt ((C.smoothMean.2.differentiable (by simp)) s).hasDerivAt
    hw.hasDerivAt (Eventually.of_forall C.inverse)
  have he : matrixDerivative (C.matrixLift w) s = _ :=
    funext fun i => funext fun j => (hV i j).deriv
  unfold liftedSq
  rw [he]
  exact metric_decomposition (C.inverse s) ..

private def horizontalRate (C : GaussianCurve) (s : ℝ) : ℝ :=
  (C.v s * deriv C.u s - C.u s * deriv C.v s) / 2

private theorem rate_continuous (C : GaussianCurve) : Continuous C.horizontalRate :=
  ((C.smoothMean.2.continuous.mul C.smoothMean.1.continuous_deriv_one).sub
    (C.smoothMean.1.continuous.mul C.smoothMean.2.continuous_deriv_one)).div_const 2

/-- The horizontal skew curve with specified initial value, given by a quadrature. -/
def horizontalGauge (C : GaussianCurve) (s₀ w₀ s : ℝ) : ℝ :=
  w₀ + ∫ t in s₀..s, C.horizontalRate t

theorem horizontalGauge_initial (C : GaussianCurve) (s₀ w₀ : ℝ) :
    C.horizontalGauge s₀ w₀ s₀ = w₀ := by simp [horizontalGauge]

theorem horizontalGauge_deriv (C : GaussianCurve) (s₀ w₀ s : ℝ) :
    HasDerivAt (C.horizontalGauge s₀ w₀) (C.horizontalRate s) s :=
  (intervalIntegral.integral_hasDerivAt_right (C.rate_continuous.intervalIntegrable s₀ s)
    C.rate_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter C.rate_continuous.continuousAt).const_add w₀

theorem horizontalGauge_preserves_speed (C : GaussianCurve) (s₀ w₀ s : ℝ) :
    C.liftedSq (C.horizontalGauge s₀ w₀) s = C.fisherSq s := by
  have hw := C.horizontalGauge_deriv s₀ w₀ s
  rw [C.path_decomposition hw.differentiableAt, hw.deriv]
  unfold verticalSpeed horizontalRate
  ring

theorem horizontalGauge_contDiff (C : GaussianCurve) (s₀ w₀ : ℝ) :
    ContDiff ℝ 1 (C.horizontalGauge s₀ w₀) := by
  apply contDiff_one_iff_deriv.mpr
  have he : deriv (C.horizontalGauge s₀ w₀) = C.horizontalRate :=
    funext fun t => (C.horizontalGauge_deriv s₀ w₀ t).deriv
  exact ⟨fun t => (C.horizontalGauge_deriv s₀ w₀ t).differentiableAt, he ▸ C.rate_continuous⟩

def fisherLength (C : GaussianCurve) : ℝ :=
  ∫ s in 0..1, Real.sqrt (C.fisherSq s)

def liftedLength (C : GaussianCurve) (w : ℝ → ℝ) : ℝ :=
  ∫ s in 0..1, Real.sqrt (C.liftedSq w s)

theorem horizontalGauge_preserves_length (C : GaussianCurve) (s₀ w₀ : ℝ) :
    C.liftedLength (C.horizontalGauge s₀ w₀) = C.fisherLength :=
  intervalIntegral.integral_congr (fun s _ => congrArg Real.sqrt (C.horizontalGauge_preserves_speed s₀ w₀ s))

theorem fisherSq_continuous (C : GaussianCurve) : Continuous C.fisherSq := by
  have hp := C.smoothPrec.1.continuous
  have hq := C.smoothPrec.2.1.continuous
  have hr := C.smoothPrec.2.2.continuous
  have hi := C.smoothCov.1.continuous_deriv_one
  have hj := C.smoothCov.2.1.continuous_deriv_one
  have hk := C.smoothCov.2.2.continuous_deriv_one
  have hu := C.smoothMean.1.continuous_deriv_one
  have hv := C.smoothMean.2.continuous_deriv_one
  unfold fisherSq fisherSpeedSq
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [sym2]
  fun_prop

/-- Projecting any C¹ lifted curve decreases its length. -/
theorem fisherLength_le_liftedLength (C : GaussianCurve) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    C.fisherLength ≤ C.liftedLength w := by
  have hsplit := funext fun t => C.path_decomposition ((hw.differentiable (by simp)) t)
  have hc : Continuous (C.liftedSq w) := by
    change Continuous (fun t => C.liftedSq w t)
    rw [hsplit]
    have hf := C.fisherSq_continuous
    have hp := C.smoothPrec.1.continuous
    have hq := C.smoothPrec.2.1.continuous
    have hr := C.smoothPrec.2.2.continuous
    have hu := C.smoothMean.1.continuous
    have hv := C.smoothMean.2.continuous
    have hdu := C.smoothMean.1.continuous_deriv_one
    have hdv := C.smoothMean.2.continuous_deriv_one
    have hdw := hw.continuous_deriv_one
    unfold verticalSpeed
    fun_prop
  apply intervalIntegral.integral_mono_on (by norm_num)
    (C.fisherSq_continuous.sqrt.intervalIntegrable _ _) (hc.sqrt.intervalIntegrable _ _)
  intro t _
  apply Real.sqrt_le_sqrt
  rw [C.path_decomposition ((hw.differentiable (by simp)) t)]
  have hd : 0 < C.p t*C.r t-(C.q t)^2 := by simpa [sym2, Matrix.det_fin_two, sq] using (C.positive t).det_pos
  exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))

/-- The endpoints are five independent mean/covariance coordinates. -/
def coordinates (C : GaussianCurve) (s : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (C.u s, C.v s, C.a s, C.b s, C.c s)

abbrev Between (x y : ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {C : GaussianCurve // C.coordinates 0 = x ∧ C.coordinates 1 = y}

abbrev GaugeFrom (w₀ : ℝ) := {w : ℝ → ℝ // ContDiff ℝ 1 w ∧ w 0 = w₀}

/-- Equality of the two path-length infima in Cholesky coordinates. The lifted path
starts at a prescribed skew coordinate and can end anywhere in the target fiber. -/
theorem path_distance_to_fiber (x y : ℝ × ℝ × ℝ × ℝ × ℝ) (w₀ : ℝ) :
    (⨅ C : Between x y, ENNReal.ofReal C.val.fisherLength) =
    ⨅ (C : Between x y) (w : GaugeFrom w₀), ENNReal.ofReal (C.val.liftedLength w.val) := by
  apply le_antisymm
  · refine le_iInf fun C => le_iInf fun w => ?_
    exact (iInf_le (fun C : Between x y => ENNReal.ofReal C.val.fisherLength) C).trans
      (ENNReal.ofReal_le_ofReal (C.val.fisherLength_le_liftedLength w.property.1))
  · refine le_iInf fun C => ?_
    let w : GaugeFrom w₀ := ⟨C.val.horizontalGauge 0 w₀, C.val.horizontalGauge_contDiff 0 w₀,
      C.val.horizontalGauge_initial 0 w₀⟩
    calc
      _ ≤ ⨅ u : GaugeFrom w₀, ENNReal.ofReal (C.val.liftedLength u.val) := iInf_le _ C
      _ ≤ ENNReal.ofReal (C.val.liftedLength w.val) := iInf_le _ w
      _ = _ := congrArg ENNReal.ofReal (C.val.horizontalGauge_preserves_length 0 w₀)

end GaussianCurve
end
end GaussianEndpoint.HorizontalMetric
