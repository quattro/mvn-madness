import GaussianEndpoint.GermArithmetic
import GaussianEndpoint.Parameter
import GaussianEndpoint.HorizontalPaths

/-! Representing the five observable Gaussian coordinates also represents
their precision matrix, by inversion of the covariance matrix. -/
namespace GaussianEndpoint
open MeromorphicGerm HorizontalMetric Filter
open scoped Topology
noncomputable section

structure RepresentedGaussian {a : ℝ} (F : IntermediateField (RationalParameter a) (At a))
    (C : ℝ → GaussianCurve) (s : ℝ → ℝ) : Prop where
  meanU : RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).u (s t))
  meanV : RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).v (s t))
  covA : RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).a (s t))
  covB : RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).b (s t))
  covC : RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).c (s t))

theorem RepresentedGaussian.precision {a : ℝ} {F : IntermediateField (RationalParameter a) (At a)}
    {C : ℝ → GaussianCurve} {s : ℝ → ℝ} (h : RepresentedGaussian F C s) :
    RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).p (s t)) ∧
    RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).q (s t)) ∧
    RepresentsIn (F.restrictScalars ℂ) (fun t => (C t).r (s t)) := by
  let D (t : ℝ) := (C t).a (s t)*(C t).c (s t) - (C t).b (s t)^2
  have det : RepresentsIn (F.restrictScalars ℂ) D := (h.covA.mul h.covC).sub (h.covB.pow 2)
  have hx (t : ℝ) :
      ((C t).c (s t)/D t = (C t).p (s t)) ∧ (0-(C t).b (s t))/D t = (C t).q (s t) ∧
      (C t).a (s t)/D t = (C t).r (s t) := by
    let H := C t
    let x := s t
    have hc := (H.positive x).inv
    rw [Matrix.inv_eq_left_inv (H.inverse x)] at hc
    have hn : D t ≠ 0 := by simpa [D,sym2,Matrix.det_fin_two,sq,H,x] using hc.det_pos.ne'
    have E (i j : Fin 2) := congrFun (congrFun (H.inverse x) i) j
    have e0 := E 0 0
    have e1 := E 1 0
    have e2 := E 0 1
    have e3 := E 1 1
    simp [sym2,Matrix.mul_apply,Fin.sum_univ_succ,H,x] at e0 e1 e2 e3
    simp only [div_eq_iff hn,D]
    exact ⟨by grobner,by grobner,by grobner⟩
  exact ⟨(h.covC.div det).congr (Eventually.of_forall fun t => (hx t).1),
    (((RepresentsIn.const _ 0).sub h.covB).div det).congr (Eventually.of_forall fun t => (hx t).2.1),
    (h.covA.div det).congr (Eventually.of_forall fun t => (hx t).2.2)⟩

end
end GaussianEndpoint
