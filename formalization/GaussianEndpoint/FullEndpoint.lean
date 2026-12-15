import GaussianEndpoint.EndpointFormulas
import GaussianEndpoint.FullDistance
import GaussianEndpoint.NormalizedGaussianOutputs
import GaussianEndpoint.FiniteSelection

/-! The distance, midpoint and arc-length sample obstructions on one open set
of full bivariate Gaussian endpoint pairs, with a uniform absolute sample length. -/

namespace GaussianEndpoint.FullEndpoint
open Matrix Filter AffineFisher FullDistance NormalizedWitness FisherDistance HorizontalMetric MeromorphicGerm
open scoped Topology Differential
noncomputable section

/-- A constant-speed minimizing path, unique in its Gaussian coordinates on the segment. -/
def UniqueMinimizer (x : Point × Point) : Prop :=
  ∃ C : GaussianCurve, Minimizes x.1 x.2 C ∧
    ∀ P : GaussianCurve, Minimizes x.1 x.2 P → ∀ s ∈ Set.Icc 0 1, P.coordinates s = C.coordinates s

private theorem transport_unique {p : Params} (A : Mˣ) (z : V)
    (unique : ∃ C : GaussianCurve, IsPathMinimizer p C ∧ ∀ P, IsPathMinimizer p P →
      ∀ s ∈ Set.Icc 0 1, P.coordinates s = C.coordinates s) :
    UniqueMinimizer (affineSlice A z p p.1) := by
  obtain ⟨C,⟨ends,hC⟩,hu⟩ := unique
  have hcn : Minimizes source (target p.1 p.2.1 p.2.2.1 p.2.2.2) C := ⟨ends,hC⟩
  refine ⟨push A z C,push_minimizes hcn A z,?_⟩
  intro P hP s hs
  have hback := pull_minimizes A z hP
  have eq := hu _ ⟨hback.1,hback.2⟩ s hs
  have h := congrArg (transform A z) eq
  rw [push_coordinates,redo] at h
  exact h

/-- Every possible choice of minimizing curves on the raw endpoint slice obeys
the three coordinate-formula exclusions. The two absolute evaluations lie on the segment. -/
def PathExclusions (d a : ℝ) (slice : ℝ → Point × Point) : Prop :=
  ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 a, Minimizes (slice t).1 (slice t).2 (C t)) →
    (∀ᶠ t in 𝓝 a, 2*d < (C t).fisherLength) ∧
    ¬ HasGaussianFormula a C (fun _ => 1/2) ∧
    (∀ s : ℝ → ℝ, (∀ᶠ t in 𝓝 a, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (HasGaussianFormula a C s ∧ HasGaussianFormula a C (fun t => 2*s t))) ∧
    ¬ (HasGaussianFormula a C (fun t => d/(C t).fisherLength) ∧
       HasGaussianFormula a C (fun t => 2*d/(C t).fisherLength))

private theorem path_exclusions :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∀ (A : Mˣ) (z : V), PathExclusions d p.1 (affineSlice A z p) := by
  obtain ⟨d,hd,ha⟩ := absolute_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  refine ⟨d,hd,?_⟩
  filter_upwards [NormalizedWitness.no_independent_midpoint_selection.{0}, NormalizedWitness.no_independent_two_sample_selection.{0,0},ha]
    with p hm ht hl huv A z C hc
  let B := fun t => push A⁻¹ (-((↑(A⁻¹):AffineFisher.M)*ᵥz)) (C t)
  have hb : ∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (B t) := by
    filter_upwards [hc] with t hc
    have m := pull_minimizes A z hc
    exact ⟨m.1,m.2⟩
  have length : ∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength := by
    simpa only [B,push_length] using (hl huv B hb).1
  have two (s : ℝ → ℝ) (range : ∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) :
      ¬ (HasGaussianFormula p.1 C s ∧ HasGaussianFormula p.1 C (fun t => 2*s t)) := by
    rintro ⟨h₁,h₂⟩
    obtain ⟨n,M,hM⟩ := (h₁.push A⁻¹ (-((↑(A⁻¹):AffineFisher.M)*ᵥz))).menu
    obtain ⟨m,N,hN⟩ := (h₂.push A⁻¹ (-((↑(A⁻¹):AffineFisher.M)*ᵥz))).menu
    exact ht huv _ _ M N B s hb range (hM.and hN)
  refine ⟨length,?_,two,?_⟩
  · intro hf
    obtain ⟨n,M,hM⟩ := (hf.push A⁻¹ (-((↑(A⁻¹):AffineFisher.M)*ᵥz))).menu
    exact hm huv _ M B hb hM
  · have h := two (fun t => d/(C t).fisherLength) (length.mono fun t ht => by
      have pos : 0 < (C t).fisherLength := by linarith
      constructor
      · exact div_pos hd pos
      · rw [← mul_div_assoc]
        exact (div_le_one pos).mpr ht.le)
    simpa only [mul_div_assoc] using h

private theorem no_scalar {a : ℝ} {f : ℝ → ℝ} (ha : AnalyticAt ℝ f a)
    (ht : ∀ F : IntermediateField (RationalParameter a) (At a), RankOneInverseTower F →
      Transcendental F (ofReal f ha)) : ¬ HasScalarFormula a f := by
  rintro ⟨n,M,hf⟩
  have avoid := eventually_avoids_finite_branches ha (fun i => (M i).field)
    (fun i => (M i).value) (fun i => ht _ (M i).tower) (fun i => (M i).represents)
  obtain ⟨_,ne,i,eq⟩ := (avoid.and hf).exists
  exact ne i eq.symm

theorem no_distance_formulas {a : ℝ} {f : ℝ → ℝ} (h : Excluded a f) :
    ¬ HasScalarFormula a f ∧ ¬ HasScalarFormula a (deriv f) := by
  obtain ⟨hf,ht⟩ := h
  exact ⟨no_scalar hf fun F hF => (ht F hF).1, no_scalar hf.deriv fun F hF => by
    rw [← MeromorphicGerm.derivation_ofReal hf]
    exact (ht F hF).2⟩

/-- One fixed positive absolute length and a nonempty open set of raw endpoint pairs
witness all obstructions. At each pair the source remains fixed along an explicit
affinely transformed first-variance slice. -/
theorem open_endpoint_obstructions :
    ∃ (O : Set (Point × Point)) (d : ℝ), IsOpen O ∧ O.Nonempty ∧ 0 < d ∧
      ∀ x ∈ O, UniqueMinimizer x ∧ ∃ (p : Params) (A : Mˣ) (z : V),
        0 < p.2.1 ∧ p.2.1 < p.1 ∧ positiveMeans p ∧ x = affineSlice A z p p.1 ∧
        AnalyticAt ℝ (affineSlice A z p) p.1 ∧
        (∃ i : Fin 2, 0 < ((A:M) i 0)^2 ∧ ∀ t,
          HasDerivAt (fun s => cov (affineSlice A z p s).2 i i) (((A:M) i 0)^2) t) ∧
        Excluded p.1 (rawDistance ∘ affineSlice A z p) ∧
        (¬ HasScalarFormula p.1 (rawDistance ∘ affineSlice A z p) ∧
         ¬ HasScalarFormula p.1 (deriv (rawDistance ∘ affineSlice A z p))) ∧
        PathExclusions d p.1 (affineSlice A z p) := by
  obtain ⟨d,hd,hpaths⟩ := path_exclusions
  have hb : ∀ᶠ p : Params in 𝓝 base, 0 < p.2.1 :=
    continuousAt_const.eventually_lt (by fun_prop) (by norm_num)
  have hab : ∀ᶠ p : Params in 𝓝 base, p.2.1 < p.1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num)
  have near := hb.and (hab.and (NormalizedDistance.inverse_fisher_distance_obstruction.and
    (unique_minimizing_path.and hpaths)))
  obtain ⟨W,sub,wo,wb⟩ := mem_nhds_iff.mp near
  let U := W ∩ {p | positiveMeans p}
  have op : IsOpen U := wo.inter (isOpen_lt continuous_const
    (show Continuous (fun p : Params => p.2.2.1*p.2.2.2) by fun_prop))
  have ct : ContinuousAt (fun t : ℝ => ((8,2,t,t) : Params)) 0 := by fun_prop
  have nh := ct.tendsto.eventually (wo.mem_nhds wb)
  have pos := (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0)
  obtain ⟨t,wt,gt⟩ := ((nh.filter_mono nhdsWithin_le_nhds).and pos).exists
  have mem : ((8,2,t,t) : Params) ∈ U := ⟨wt,mul_pos gt gt⟩
  obtain ⟨O,openO,center,frames⟩ := AffineChart.open_frame_chart op mem (by norm_num)
  refine ⟨O,d,openO,⟨_,center⟩,hd,?_⟩
  intro x hx
  obtain ⟨p,hp,A,z,rfl⟩ := frames x hx
  obtain ⟨b,ab,dist,unique,paths⟩ := sub hp.1
  have e := along_affine A z p (dist hp.2)
  exact ⟨transport_unique A z (unique hp.2),p,A,z,b,ab,hp.2,rfl,analytic_slice ..,
    regular_slice ..,e,no_distance_formulas e,paths hp.2 A z⟩

def gaussianPairs : Set (Point × Point) :=
  {x | (cov x.1).PosDef ∧ (cov x.2).PosDef}

private theorem valid_endpoints {x : Point × Point} (h : UniqueMinimizer x) : x ∈ gaussianPairs := by
  obtain ⟨C,hC,_⟩ := h
  have pos (t : ℝ) : (cov (C.coordinates t)).PosDef := by
    have hc := (C.positive t).inv
    rw [Matrix.inv_eq_left_inv (C.inverse t)] at hc
    exact hc
  exact ⟨hC.1.1 ▸ pos 0,hC.1.2 ▸ pos 1⟩

/-- Every open domain dense among valid Gaussian pairs contains a witness pair
and a whole local segment of its obstructing line. The same positive absolute
length works for all such domains. -/
theorem obstruction_on_dense_open :
    ∃ d : ℝ, 0 < d ∧ ∀ D : Set (Point × Point), IsOpen D → gaussianPairs ⊆ closure D →
      ∃ (p : Params) (A : Mˣ) (z : V),
        UniqueMinimizer (affineSlice A z p p.1) ∧
        (∀ᶠ t in 𝓝 p.1, affineSlice A z p t ∈ D) ∧
        (¬ HasScalarFormula p.1 (rawDistance ∘ affineSlice A z p)) ∧
        PathExclusions d p.1 (affineSlice A z p) := by
  obtain ⟨O,d,op,nonempty,hd,ob⟩ := open_endpoint_obstructions
  refine ⟨d,hd,?_⟩
  intro D od dense
  obtain ⟨y,hy⟩ := nonempty
  have closureAt := dense (valid_endpoints (ob y hy).1)
  obtain ⟨x,xo,xd⟩ := mem_closure_iff.mp closureAt O op hy
  obtain ⟨unique,p,A,z,_,_,_,hx,analytic,_,_,dist,paths⟩ := ob x xo
  subst x
  exact ⟨p,A,z,unique,analytic.continuousAt.tendsto.eventually (od.mem_nhds xd),dist.1,paths⟩

end
end GaussianEndpoint.FullEndpoint
