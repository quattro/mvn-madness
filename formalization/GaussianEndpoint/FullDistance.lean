import GaussianEndpoint.AdmissibleEndpoint
import GaussianEndpoint.AffineChart
import GaussianEndpoint.NormalizedDistance

/-! Scalar Fisher distance obstructions for open sets of unstandardized
bivariate Gaussian endpoint pairs. -/

namespace GaussianEndpoint.FullDistance
open AffineFisher NormalizedWitness FisherDistance MeromorphicGerm
open scoped Topology Differential
noncomputable section

/-- A straight line in the raw coordinates of an endpoint pair. Its parameter
is the first variance before the fixed affine change of observations. -/
def affineSlice (A : Mˣ) (z : V) (p : Params) (t : ℝ) : Point × Point :=
  (transform A z source,transform A z (target t p.2.1 p.2.2.1 p.2.2.2))

def rawDistance (x : Point × Point) := (AffineFisher.distance x.1 x.2).toReal

def Excluded (a : ℝ) (d : ℝ → ℝ) : Prop :=
  ∃ hd : AnalyticAt ℝ d a,
    ∀ F : IntermediateField (RationalParameter a) (At a), FieldCopies.Admissible F →
      Transcendental F (ofReal _ hd) ∧ Transcendental F (ofReal _ hd)′

theorem along_affine (A : Mˣ) (z : V) (p : Params)
    (h : Excluded p.1 (fun t => NormalizedDistance.fisher (t,p.2))) :
    Excluded p.1 (rawDistance ∘ affineSlice A z p) := by
  have eq : rawDistance ∘ affineSlice A z p = fun t => NormalizedDistance.fisher (t,p.2) := by
    funext t
    exact congrArg ENNReal.toReal (distance_transform A z source (target t p.2.1 p.2.2.1 p.2.2.2))
  rwa [eq]

/-- Every input coordinate is an affine polynomial in the slice parameter. -/
theorem affine_slice_formula (A : Mˣ) (z : V) (p : Params) (t : ℝ) :
    affineSlice A z p t = affineSlice A z p 0 +
      t • (affineSlice A z p 1 - affineSlice A z p 0) := by
  ext <;> simp [affineSlice,transform,point,mean,cov,congruence,
    HorizontalMetric.sym2,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem analytic_slice (A : Mˣ) (z : V) (p : Params) (t : ℝ) :
    AnalyticAt ℝ (affineSlice A z p) t := by
  unfold affineSlice transform point mean cov congruence source target HorizontalMetric.sym2
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop

theorem diagonal_covariance (A : Mˣ) (z : V) (p : Params) (i : Fin 2) (s : ℝ) :
    cov (affineSlice A z p s).2 i i = ((A:M) i 0)^2*s + ((A:M) i 1)^2*p.2.1 := by
  fin_cases i <;>
    simp [affineSlice,cov,transform,point,congruence,target,HorizontalMetric.sym2,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.transpose_apply] <;> ring

/-- At least one raw diagonal covariance coordinate on the target has strictly
positive, constant derivative. Thus the displayed line is a regular slice. -/
theorem regular_slice (A : Mˣ) (z : V) (p : Params) :
    ∃ i : Fin 2, 0 < ((A:M) i 0)^2 ∧ ∀ t : ℝ,
      HasDerivAt (fun s => cov (affineSlice A z p s).2 i i) (((A:M) i 0)^2) t := by
  have col : ∃ i : Fin 2, (A:M) i 0 ≠ 0 := by
    by_contra! no
    have h := congrFun (congrFun A.inv_mul 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, no, mul_zero, add_zero, Matrix.one_apply_eq] at h
    exact zero_ne_one h
  obtain ⟨i,hi⟩ := col
  refine ⟨i,sq_pos_of_ne_zero hi,fun t => ?_⟩
  simp_rw [diagonal_covariance]
  convert (((hasDerivAt_id t).const_mul (((A:M) i 0)^2)).add_const (((A:M) i 1)^2*p.2.1)) using 1 <;> simp

/-- Every linear observable of the ten raw endpoint entries is represented over
the rational parameter field, in particular each individual raw entry. -/
theorem coordinates_rational (A : Mˣ) (z : V) (p : Params) (a : ℝ)
    (L : Point × Point →ₗ[ℝ] ℝ) :
    RepresentsIn (RationalParameter a) (fun t => L (affineSlice A z p t)) := by
  let F := RationalParameter a
  have coord : RepresentsIn F id :=
    RepresentsIn.of_mem (hf := analyticAt_id) (IntermediateField.mem_adjoin_simple_self ℂ (coordinate a))
  apply ((RepresentsIn.const F (L (affineSlice A z p 0))).add
    (coord.mul (RepresentsIn.const F (L (affineSlice A z p 1-affineSlice A z p 0))))).congr
  apply Filter.Eventually.of_forall
  intro t
  exact (by rw [affine_slice_formula A z p t,map_add,map_smul]; rfl :
    L (affineSlice A z p t) = L (affineSlice A z p 0)+t*L (affineSlice A z p 1-affineSlice A z p 0)).symm

private def rawVariance (i : Fin 2) : Point × Point →ₗ[ℝ] ℝ where
  toFun x := cov x.2 i i
  map_add' x y := by fin_cases i <;> rfl
  map_smul' r x := by fin_cases i <;> rfl

/-- The raw endpoint coordinates generate the whole rational parameter field:
a varying diagonal entry recovers the parameter by an affine inverse. -/
theorem coordinate_field (A : Mˣ) (z : V) (p : Params) (a : ℝ)
    (F : IntermediateField ℂ (At a)) :
    (∀ L : Point × Point →ₗ[ℝ] ℝ, RepresentsIn F (fun t => L (affineSlice A z p t))) ↔
      RationalParameter a ≤ F := by
  refine ⟨fun all => ?_,fun h L => (coordinates_rational A z p a L).mono h⟩
  obtain ⟨i,hi,_⟩ := regular_slice A z p
  have obs := all (rawVariance i)
  have back : RepresentsIn F id := by
    apply ((obs.sub (RepresentsIn.const F (((A:M) i 1)^2*p.2.1))).div
      (RepresentsIn.const F (((A:M) i 0)^2))).congr
    apply Filter.Eventually.of_forall
    intro t
    change (cov (affineSlice A z p t).2 i i-_)/_ = t
    rw [diagonal_covariance,add_sub_cancel_right]
    exact mul_div_cancel_left₀ _ hi.ne'
  exact IntermediateField.adjoin_simple_le_iff.mpr (back.mem analyticAt_id)

theorem open_endpoint_distance_obstruction :
    ∃ O : Set (Point × Point), IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O,
      ∃ (p : Params) (A : Mˣ) (z : V), 0 < p.2.1 ∧ p.2.1 < p.1 ∧ positiveMeans p ∧
        x = affineSlice A z p p.1 ∧ AnalyticAt ℝ (affineSlice A z p) p.1 ∧
        (∃ i : Fin 2, 0 < ((A:M) i 0)^2 ∧ ∀ t,
          HasDerivAt (fun s => cov (affineSlice A z p s).2 i i) (((A:M) i 0)^2) t) ∧
        Excluded p.1 (rawDistance ∘ affineSlice A z p) := by
  obtain ⟨U,openU,⟨p,hp⟩,ob⟩ := NormalizedDistance.open_distance_of FieldCopies.formulas FieldCopies.all_distance
  obtain ⟨O,openO,center,frames⟩ := AffineChart.open_frame_chart openU hp (ob p hp).2.1
  refine ⟨O,openO,⟨_,center⟩,?_⟩
  intro x hx
  obtain ⟨p,hp,A,z,eq⟩ := frames x hx
  obtain ⟨b,ab,uv,h⟩ := ob p hp
  exact ⟨p,A,z,b,ab,uv,eq,analytic_slice ..,regular_slice ..,along_affine A z p h⟩

end
end GaussianEndpoint.FullDistance
