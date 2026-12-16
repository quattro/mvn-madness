import GaussianEndpoint.NormalizedWitness
import GaussianEndpoint.AffineFisher
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Local coordinates for pairs of bivariate Gaussian endpoints from a normalized
diagonal pair and a common affine frame. -/

namespace GaussianEndpoint.AffineChart
open Filter Set NormalizedWitness FisherDistance
open scoped Topology
noncomputable section

private abbrev Pnt := ℝ × ℝ × ℝ × ℝ × ℝ
private abbrev Vars := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) × Params

private def center (p : Params) : Vars := ((1,0,0,1),(0,0),p)

private def chart (x : Vars) : Pnt × Pnt :=
  let (l,m,n,r) := x.1
  let (z,s) := x.2.1
  let (a,b,u,v) := x.2.2
  ((z,s,l^2+m^2,l*n+m*r,n^2+r^2),
    (z+l*u+m*v,s+n*u+r*v,a*l^2+b*m^2,a*l*n+b*m*r,a*n^2+b*r^2))

private def velocity (p : Params) (d : Vars) : Pnt × Pnt :=
  let (l,m,n,r) := d.1
  let (z,s) := d.2.1
  let (a,b,u,v) := d.2.2
  ((z,s,2*l,n+m,2*r),
    (z+l*p.2.2.1+u+m*p.2.2.2,s+n*p.2.2.1+r*p.2.2.2+v,
      a+2*p.1*l,p.1*n+p.2.1*m,b+2*p.2.1*r))

private theorem smooth : ContDiff ℝ 1 chart := by unfold chart; dsimp; fun_prop

set_option maxHeartbeats 1500000 in
private theorem differential (p : Params) (d : Vars) :
    fderiv ℝ chart (center p) d = velocity p d := by
  have ht := (smooth.differentiable (by norm_num)).differentiableAt (x := center p) |>.hasFDerivAt
  have h := ht.hasLineDerivAt d
  apply HasDerivAt.unique h
  change HasDerivAt (fun t : ℝ => chart (center p + t • d)) (velocity p d) 0
  unfold chart center velocity
  dsimp [Prod.smul_mk, smul_eq_mul]
  repeat' apply HasDerivAt.prodMk
  all_goals
    apply HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop))
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,pow_two,deriv_id'']
  all_goals ring

private theorem differential_surjective {p : Params} (ab : p.2.1 ≠ p.1) :
    Function.Surjective (fderiv ℝ chart (center p)) := by
  rintro ⟨⟨z,s,A,B,C⟩,z',s',A',B',C'⟩
  let l := A/2
  let m := (B'-p.1*B)/(p.2.1-p.1)
  let n := B-m
  let r := C/2
  use ((l,m,n,r),(z,s),(A'-2*p.1*l,C'-2*p.2.1*r,
    z'-z-l*p.2.2.1-m*p.2.2.2,s'-s-n*p.2.2.1-r*p.2.2.2))
  rw [differential]
  dsimp [velocity,l,m,n,r]
  ext <;> dsimp <;> field_simp [sub_ne_zero.mpr ab] <;> ring

private theorem chart_center (p : Params) :
    chart (center p) = (source,target p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp [chart,center,source,target]

private theorem image_neighborhood {p : Params} (hab : p.2.1 < p.1) {U : Set Vars}
    (hU : U ∈ 𝓝 (center p)) : chart '' U ∈ 𝓝 (source,target p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have smoothAt := smooth.contDiffAt (x := center p)
  have h := smoothAt.hasStrictFDerivAt_fderiv (by norm_num)
  rw [← chart_center]
  rw [← h.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (differential_surjective hab.ne))]
  exact image_mem_map hU

open AffineFisher Matrix

private def mat (x : Vars) : M := !![x.1.1, x.1.2.1; x.1.2.2.1, x.1.2.2.2]
private def translation (x : Vars) : V := ![x.2.1.1,x.2.1.2]

private theorem chart_frame (x : Vars) (A : Mˣ) (eqn : (A : M) = mat x) :
    chart x = (transform A (translation x) source,
      transform A (translation x) (target x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)) := by
  ext <;> simp [transform,point,mean,cov,congruence,chart,eqn,mat,translation,
    HorizontalMetric.sym2,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

/-- An open set of normalized parameters with distinct covariance eigenvalues generates
a full neighborhood of the corresponding pair in ten-dimensional endpoint coordinates. -/
theorem open_frame_chart {U : Set Params} (ho : IsOpen U) {p : Params} (hp : p ∈ U)
    (hab : p.2.1 < p.1) :
    ∃ O : Set (Point × Point), IsOpen O ∧
      (source,target p.1 p.2.1 p.2.2.1 p.2.2.2) ∈ O ∧
      ∀ x ∈ O, ∃ q ∈ U, ∃ A : Mˣ, ∃ z : V,
        x = (transform A z source,transform A z (target q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
  let W := {x : Vars | x.2.2 ∈ U ∧ (mat x).det ≠ 0}
  have hc : ContinuousAt (fun x => (mat x).det) (center p) := by
    simp [mat, Matrix.det_fin_two]
    fun_prop
  have hW : W ∈ 𝓝 (center p) :=
    ((show ContinuousAt (fun x : Vars => x.2.2) (center p) by fun_prop).eventually (ho.mem_nhds hp)).and
      (hc.eventually_ne (by simp [mat,center, Matrix.det_fin_two] : (mat (center p)).det ≠ 0))
  obtain ⟨O,hO,openO,inO⟩ := mem_nhds_iff.mp (image_neighborhood hab hW)
  refine ⟨O,openO,inO,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hO hy
  have unit : IsUnit (mat x) := (mat x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hx.2)
  exact ⟨x.2.2,hx.1,unit.unit,translation x,chart_frame x unit.unit unit.unit_spec⟩

end
end GaussianEndpoint.AffineChart
