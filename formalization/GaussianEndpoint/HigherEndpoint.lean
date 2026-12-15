import GaussianEndpoint.MarginalDistance
import GaussianEndpoint.FullEndpoint

/-! The obstruction on an affine line of Gaussian pairs in each dimension
2+n. The independent coordinates are imposed only at the two endpoints. -/
namespace GaussianEndpoint.Marginal
open Matrix Filter HorizontalMetric AffineFisher FullDistance FullEndpoint
open scoped Topology
noncomputable section
variable {n : ℕ}

def pair (n : ℕ) (x : Point × Point) : Joint n × Joint n :=
  (product n x.1,product n x.2)

def Curve.mean (C : Curve n) (s : ℝ) : Index n → ℝ :=
  Sum.elim (AffineFisher.mean (C.marginal.coordinates s)) (C.tailMean s)

/-- Each mean or covariance entry can use its own independent menu. -/
def HasJointFormula (a : ℝ) (C : ℝ → Curve n) (s : ℝ → ℝ) : Prop :=
  (∀ i, HasScalarFormula a (fun t ↦ (C t).mean (s t) i)) ∧
    ∀ i j, HasScalarFormula a (fun t ↦ (C t).covariance (s t) i j)

theorem HasJointFormula.marginal {a : ℝ} {C : ℝ → Curve n} {s : ℝ → ℝ}
    (h : HasJointFormula a C s) : HasGaussianFormula a (fun t ↦ (C t).marginal) s := by
  intro i
  fin_cases i
  · exact h.1 (.inl 0)
  · exact h.1 (.inl 1)
  · exact h.2 (.inl 0) (.inl 0)
  · exact h.2 (.inl 0) (.inl 1)
  · exact h.2 (.inl 1) (.inl 1)

def Exclusions (d a : ℝ) (L : ℝ → Joint n × Joint n) : Prop :=
  (∃ C, Minimizes (L a).1 (L a).2 C) ∧
  (¬ HasScalarFormula a (fun t ↦ (distance (L t).1 (L t).2).toReal)) ∧
  ∀ C : ℝ → Curve n, (∀ᶠ t in 𝓝 a, Minimizes (L t).1 (L t).2 (C t)) →
    (∀ᶠ t in 𝓝 a, 2*d < (C t).length) ∧
    ¬ HasJointFormula a C (fun _ ↦ 1/2) ∧
    (∀ s : ℝ → ℝ, (∀ᶠ t in 𝓝 a, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (HasJointFormula a C s ∧ HasJointFormula a C (fun t ↦ 2*s t))) ∧
    ¬ (HasJointFormula a C (fun t ↦ d/(C t).length) ∧
       HasJointFormula a C (fun t ↦ 2*d/(C t).length))

theorem lift_exclusions (n : ℕ) {a d : ℝ} {L : ℝ → Point × Point}
    (hd : 0 < d) (h : LineExclusions d a L) : Exclusions d a (pair n ∘ L) := by
  obtain ⟨⟨P,hP,_⟩,_,dist,paths⟩ := h
  refine ⟨⟨_,product_minimizes n hP⟩,?_,?_⟩
  · simpa only [Function.comp_apply,pair,product_distance] using
      (show ¬ HasScalarFormula a (fun t ↦ (AffineFisher.distance (L t).1 (L t).2).toReal) from dist.1)
  intro C hc
  have hp := hc.mono fun _ h ↦ project_minimizer h
  obtain ⟨len,mid,two,_⟩ := paths (fun t ↦ (C t).marginal) (hp.mono fun _ h ↦ h.1)
  have len' : ∀ᶠ t in 𝓝 a, 2*d < (C t).length :=
    (hp.and len).mono fun t h ↦ h.1.2.symm ▸ h.2
  have dual (s : ℝ → ℝ) (hs : ∀ᶠ t in 𝓝 a, 0 < s t ∧ 2*s t ≤ 1) :
      ¬ (HasJointFormula a C s ∧ HasJointFormula a C (fun t ↦ 2*s t)) :=
    fun e ↦ two s hs ⟨e.1.marginal,e.2.marginal⟩
  refine ⟨len',fun e ↦ mid e.marginal,dual,?_⟩
  have abs := dual (fun t ↦ d/(C t).length) (len'.mono fun t ht ↦ by
    have pos : 0 < (C t).length := by linarith
    exact ⟨div_pos hd pos,by rw [← mul_div_assoc]; exact (div_le_one pos).mpr ht.le⟩)
  simpa only [mul_div_assoc] using abs

/-- A nonconstant affine line and a whole neighborhood of centers on
which no regular germ is available. This includes every fixed n > 0. -/
theorem all_dimensions (n : ℕ) :
    ∃ (L : ℝ → Joint n × Joint n) (a d : ℝ), 0 < d ∧ L 0 ≠ L 1 ∧
      (∀ t, L t = L 0 + t • (L 1 - L 0)) ∧ ∀ᶠ t in 𝓝 a, Exclusions d t L := by
  obtain ⟨O,d,_,⟨x,hx⟩,hd,lines⟩ := open_endpoint_lines
  obtain ⟨p,A,z,_,_,_,_,near⟩ := lines x hx
  let L := affineSlice A z p
  refine ⟨pair n ∘ L,p.1,d,hd,?_,?_,near.mono fun _ h ↦ lift_exclusions n hd h⟩
  · obtain ⟨i,hi,_⟩ := regular_slice A z p
    intro eq
    have bad : cov (affineSlice A z p 0).2 i i = cov (affineSlice A z p 1).2 i i :=
      congrArg (fun y : Joint n × Joint n ↦ cov y.2.1 i i) eq
    rw [diagonal_covariance,diagonal_covariance] at bad
    linarith
  · intro t
    change pair n (affineSlice A z p t) = _
    rw [affine_slice_formula A z p t]
    simp [L,pair,product,Prod.smul_def]

end
end GaussianEndpoint.Marginal
