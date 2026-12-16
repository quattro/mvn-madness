import GaussianEndpoint.DomainFormulas
import GaussianEndpoint.FullEndpoint

/-! Domain statements of Theorem 1.1 and Proposition 3.1.
The affine line through a point of the open set is used on an entire interval.
The regular subinterval of a proposed formula may avoid that point. -/

namespace GaussianEndpoint.FullEndpoint
open Filter AffineFisher FullDistance HorizontalMetric NormalizedWitness Domain
open scoped Topology
noncomputable section
universe u

private theorem slice_nonconstant (A : Mˣ) (z : V) (p : Params) :
    affineSlice A z p 0 ≠ affineSlice A z p 1 := by
  obtain ⟨i,hi,_⟩ := regular_slice A z p
  intro eq
  have bad := congrArg (fun x : Point × Point ↦ cov x.2 i i) eq
  simp only [diagonal_covariance] at bad
  linarith

private theorem distance_of_minimizer {x : Point × Point} {C : GaussianCurve}
    (h : Minimizes x.1 x.2 C) : rawDistance x = C.fisherLength := by
  have hn : 0 ≤ C.fisherLength := by
    rw [← h.2.2 0 (by simp)]
    exact Real.sqrt_nonneg _
  have eq : distance x.1 x.2 = ENNReal.ofReal C.fisherLength :=
    le_antisymm (iInf_le (fun P : GaussianCurve.Between x.1 x.2 ↦
      ENNReal.ofReal P.val.fisherLength) ⟨C,h.1⟩)
      (le_iInf fun P ↦ ENNReal.ofReal_le_ofReal (h.2.1 P))
  rw [rawDistance,eq,ENNReal.toReal_ofReal hn]

/-- The fixed lengths from the line theorem lie strictly inside the segment.
The minimizers used to read off the length may be chosen independently. -/
private theorem length_bound {s a : ℝ} {L : ℝ → Point × Point}
    (h : ∀ᶠ t in 𝓝 a, LineExclusions s t L) : 2*s < rawDistance (L a) := by
  classical
  let C (t : ℝ) := if u : UniqueMinimizer (L t) then u.choose else h.self_of_nhds.1.choose
  have hc : ∀ᶠ t in 𝓝 a, Minimizes (L t).1 (L t).2 (C t) := by
    filter_upwards [h] with t ht
    rw [show C t = ht.1.choose from dite_eq_left ht.1]
    exact ht.1.choose_spec.1
  rw [distance_of_minimizer (x := L a) hc.self_of_nhds]
  exact (h.self_of_nhds.2.2.2 C hc).1.self_of_nhds

/-- Proposition 3.1 together with Theorem 1.1 on the same open set.
The two observations at absolute lengths `s` and `2*s` can use independent
formulas. A choice of minimizing curves imposes no regularity on the curves
as functions of the endpoint pair. -/
theorem fixed_length_obstruction :
    ∃ (U : Set (Point × Point)) (s : ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ gaussianPairs ∧ 0 < s ∧
      (∀ x ∈ U, UniqueMinimizer x ∧ 2*s < rawDistance x) ∧
      ∀ D ⊆ U, IsOpen D → D.Nonempty →
        (¬ AdmissibleScalarOn.{u} D rawDistance) ∧
        ∀ C : Point × Point → GaussianCurve, (∀ x ∈ D, Minimizes x.1 x.2 (C x)) →
          (¬ AdmissibleOn.{u} D (fun x ↦ gaussianCoordinate (C x) (1/2))) ∧
          ¬ (AdmissibleOn.{u} D (fun x ↦ gaussianCoordinate (C x) (s/(C x).fisherLength)) ∧
             AdmissibleOn.{u} D (fun x ↦ gaussianCoordinate (C x) (2*s/(C x).fisherLength))) := by
  obtain ⟨U,s,op,ne,hs,lines⟩ := open_endpoint_lines
  have geom (x) (hx : x ∈ U) : UniqueMinimizer x ∧ 2*s < rawDistance x := by
    obtain ⟨p,A,z,_,_,_,rfl,h⟩ := lines x hx
    exact ⟨h.self_of_nhds.1,length_bound h⟩
  refine ⟨U,s,op,ne,fun x hx ↦ valid_endpoints (geom x hx).1,hs,geom,?_⟩
  intro D sub od nonempty
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨p,A,z,_,_,_,rfl,excluded⟩ := lines x (sub hx)
  let L := affineSlice A z p
  have domain : ∀ᶠ t in 𝓝 p.1, L t ∈ D :=
    (analytic_slice A z p p.1).continuousAt.tendsto.eventually (od.mem_nhds hx)
  have hn := slice_nonconstant A z p
  have affine := affine_slice_formula A z p
  constructor
  · intro h
    obtain ⟨t,e,f⟩ := h.exists_center hn affine domain excluded
    exact e.2.2.1.1 (f ())
  intro C hC
  let P (t : ℝ) := C (L t)
  have minimizers : ∀ᶠ t in 𝓝 p.1, Minimizes (L t).1 (L t).2 (P t) :=
    domain.mono fun t ht ↦ hC _ ht
  have nearby := excluded.and minimizers.eventually_nhds
  constructor
  · intro h
    obtain ⟨t,⟨e,m⟩,f⟩ := h.exists_center hn affine domain nearby
    exact (e.2.2.2 P m).2.1 f
  · rintro ⟨h,k⟩
    obtain ⟨t,⟨e,m⟩,f,g⟩ := h.exists_common_center k hn affine domain domain nearby
    exact (e.2.2.2 P m).2.2.2 ⟨f,g⟩

/-- Theorem 1.1. On a nonempty open set of valid bivariate pairs the
constant-speed minimizer is unique. Neither distance nor the five midpoint
coordinates together admit a formula on any nonempty open subset. -/
theorem local_obstruction :
    ∃ U : Set (Point × Point), IsOpen U ∧ U.Nonempty ∧ U ⊆ gaussianPairs ∧
      (∀ x ∈ U, UniqueMinimizer x) ∧
      ∀ D ⊆ U, IsOpen D → D.Nonempty →
        (¬ AdmissibleScalarOn.{u} D rawDistance) ∧
        ∀ C : Point × Point → GaussianCurve, (∀ x ∈ D, Minimizes x.1 x.2 (C x)) →
          ¬ AdmissibleOn.{u} D (fun x ↦ gaussianCoordinate (C x) (1/2)) := by
  obtain ⟨U,_,op,ne,valid,_,geom,ob⟩ := fixed_length_obstruction
  refine ⟨U,op,ne,valid,fun x hx ↦ (geom x hx).1,?_⟩
  intro D sub od nd
  obtain ⟨dist,paths⟩ := ob D sub od nd
  exact ⟨dist,fun C hC ↦ (paths C hC).1⟩

/-- The four obstructions on a domain of bivariate endpoint pairs. The
absolute evaluator is tested only at lengths valid on the segment in question. -/
def NoEndpointFormulas (D : Set (Point × Point)) : Prop :=
  (¬ AdmissibleScalarOn.{u} D rawDistance) ∧
  ∀ C : Point × Point → GaussianCurve, (∀ x ∈ D, Minimizes x.1 x.2 (C x)) →
    (¬ AdmissibleOn.{u} D (fun x ↦ gaussianCoordinate (C x) (1/2))) ∧
    (¬ AdmissibleEvaluatorOn.{u} D (fun _ ↦ 1) (fun x ↦ gaussianCoordinate (C x))) ∧
    ¬ AdmissibleEvaluatorOn.{u} D rawDistance
      (fun x s ↦ gaussianCoordinate (C x) (s/(C x).fisherLength))

/-- Any open domain meeting the witness set inherits all four obstructions.
In particular we can evaluate a fractional formula at the midpoint, and
restrict an absolute evaluator to the two uniformly valid lengths. -/
theorem evaluator_obstruction :
    ∃ U : Set (Point × Point), IsOpen U ∧ U.Nonempty ∧ U ⊆ gaussianPairs ∧
      ∀ D : Set (Point × Point), IsOpen D → (U ∩ D).Nonempty → NoEndpointFormulas.{u} D := by
  obtain ⟨U,s,op,ne,valid,hs,geom,ob⟩ := fixed_length_obstruction
  refine ⟨U,op,ne,valid,?_⟩
  intro D od nd
  obtain ⟨dist,paths⟩ := ob (U ∩ D) Set.inter_subset_left (op.inter od) nd
  refine ⟨fun h ↦ dist (h.mono Set.inter_subset_right),?_⟩
  intro C hC
  obtain ⟨mid,pair⟩ := paths C (fun x hx ↦ hC x hx.2)
  refine ⟨fun h ↦ mid (h.mono Set.inter_subset_right),?_,?_⟩
  · intro h
    exact mid ((h (1/2)).mono (fun _ hx ↦ ⟨hx.2,by norm_num⟩))
  · intro h
    have interior (r : ℝ) (hr : 0 ≤ r) (hrs : r ≤ 2*s) :
        U ∩ D ⊆ {x | x ∈ D ∧ r ∈ Set.Icc 0 (rawDistance x)} :=
      fun x hx ↦ ⟨hx.2,hr,hrs.trans (geom x hx.1).2.le⟩
    exact pair ⟨(h s).mono (interior s hs.le (by linarith)),
      (h (2*s)).mono (interior (2*s) (by positivity) le_rfl)⟩

/-- No open domain dense among valid bivariate pairs admits any of the four formulas. -/
theorem dense_open_obstruction (D : Set (Point × Point)) (od : IsOpen D)
    (dense : gaussianPairs ⊆ closure D) : NoEndpointFormulas.{u} D := by
  obtain ⟨U,op,⟨x,hx⟩,valid,ob⟩ := evaluator_obstruction
  exact ob D od (mem_closure_iff.mp (dense (valid hx)) U op hx)

end
end GaussianEndpoint.FullEndpoint
