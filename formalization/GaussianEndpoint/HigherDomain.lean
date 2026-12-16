import GaussianEndpoint.DomainFormulas
import GaussianEndpoint.HigherEndpoint

/-! Corollary 1.2 for the entire domain of Gaussian endpoint pairs in dimension
2+n. The obstructing line consists of product pairs, while the minimizing
curves and the formulas are allowed to depend on all coordinates. -/
namespace GaussianEndpoint.Marginal
open Matrix Filter Domain
open scoped Topology
noncomputable section
universe u
variable {n : ℕ}

/-- The full covariance matrix, including the cross-covariance block. -/
def jointCovariance (p : Joint n) : Big n :=
  fromBlocks (AffineFisher.cov p.1) p.2.2.1 p.2.2.1ᴴ p.2.2.2

/-- All pairs of nonsingular Gaussian distributions in dimension 2+n. -/
def gaussianPairs (n : ℕ) : Set (Joint n × Joint n) :=
  {x | (jointCovariance x.1).PosDef ∧ (jointCovariance x.2).PosDef}

theorem Minimizes.valid_pair {p q : Joint n} {C : Curve n} (h : Minimizes p q C) :
    (p,q) ∈ gaussianPairs n := by
  have pos (t : ℝ) : (jointCovariance (C.coordinates t)).PosDef := C.positive t
  exact ⟨h.1.1 ▸ pos 0,h.1.2 ▸ pos 1⟩

theorem Minimizes.distance_eq_length {p q : Joint n} {C : Curve n} (h : Minimizes p q C) :
    (distance p q).toReal = C.length := by
  have eq : distance p q = ENNReal.ofReal C.length :=
    le_antisymm
      (iInf_le (fun P : Between p q => ENNReal.ofReal P.val.length) ⟨C,h.1⟩)
      (le_iInf fun P => ENNReal.ofReal_le_ofReal (h.2.1 P))
  have nonneg : 0 ≤ C.length := (h.2.2 0 (by simp)) ▸ Real.sqrt_nonneg _
  exact (congrArg ENNReal.toReal eq).trans (ENNReal.toReal_ofReal nonneg)

/-- Mean and covariance coordinates of the Gaussian at fraction `s`.
Symmetric covariance entries appear twice, which imposes no compatibility
between the lists of branches used for the two copies. -/
def Curve.entries (C : Curve n) (s : ℝ) : Index n ⊕ (Index n × Index n) → ℝ :=
  Sum.elim (C.mean s) (fun ij ↦ C.covariance s ij.1 ij.2)

private theorem joint_formula {a : ℝ} (C : ℝ → Curve n) (s : ℝ → ℝ)
    (h : ∀ i, HasScalarFormula a (fun t ↦ (C t).entries (s t) i)) :
    HasJointFormula a C s :=
  ⟨fun i ↦ h (.inl i),fun i j ↦ h (.inr (i,j))⟩

/-- Corollary 1.2. In each dimension 2+n the distance has no admissible
formula on all endpoint pairs. Every choice of constant-speed minimizers
also rules out a midpoint formula and both kinds of path evaluator. -/
theorem all_pairs_no_formula (n : ℕ) :
    ¬ AdmissibleScalarOn.{u} (gaussianPairs n) (fun x ↦ (distance x.1 x.2).toReal) ∧
    ∀ C : Joint n × Joint n → Curve n,
      (∀ x ∈ gaussianPairs n, Minimizes x.1 x.2 (C x)) →
      (¬ AdmissibleOn.{u} (gaussianPairs n) (fun x ↦ (C x).entries (1/2))) ∧
      (¬ AdmissibleEvaluatorOn.{u} (gaussianPairs n) (fun _ ↦ 1) (fun x ↦ (C x).entries)) ∧
      ¬ AdmissibleEvaluatorOn.{u} (gaussianPairs n) (fun x ↦ (distance x.1 x.2).toReal)
        (fun x s ↦ (C x).entries (s/(C x).length)) := by
  obtain ⟨L,a,d,hd,hne,affine,excluded⟩ := all_dimensions n
  have domain : ∀ᶠ t in 𝓝 a, L t ∈ gaussianPairs n := by
    filter_upwards [excluded] with t h
    obtain ⟨P,hP⟩ := h.1
    exact hP.valid_pair
  constructor
  · intro h
    obtain ⟨t,e,f⟩ := h.exists_center hne affine domain excluded
    exact e.2.1 (f ())
  intro C hC
  let P (t : ℝ) := C (L t)
  have minimizers : ∀ᶠ t in 𝓝 a, Minimizes (L t).1 (L t).2 (P t) :=
    domain.mono fun t ht ↦ hC _ ht
  have nearby := excluded.and minimizers.eventually_nhds
  have mid : ¬ AdmissibleOn.{u} (gaussianPairs n) (fun x ↦ (C x).entries (1/2)) := by
    intro h
    obtain ⟨t,⟨e,m⟩,f⟩ := h.exists_center hne affine domain nearby
    exact (e.2.2 P m).2.1 (joint_formula P (fun _ ↦ 1/2) f)
  refine ⟨mid,?_,?_⟩
  · intro h
    exact mid ((h (1/2)).mono (fun _ hx ↦ ⟨hx,by norm_num⟩))
  intro h
  have lengths := (excluded.self_of_nhds.2.2 P minimizers).1
  have valid (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2*d) :
      ∀ᶠ t in 𝓝 a, L t ∈ {x | x ∈ gaussianPairs n ∧
        s ∈ Set.Icc 0 (distance x.1 x.2).toReal} := by
    filter_upwards [domain,minimizers,lengths] with t ht hm hl
    exact ⟨ht,hs,hm.distance_eq_length.symm ▸ hs'.trans hl.le⟩
  -- The two absolute lengths may have different regular subintervals.
  obtain ⟨t,⟨e,m⟩,f,g⟩ := (h d).exists_common_center (h (2*d)) hne affine
    (valid d hd.le (by linarith)) (valid (2*d) (by positivity) le_rfl) nearby
  exact (e.2.2 P m).2.2.2 ⟨joint_formula P (fun t ↦ d/(P t).length) f,
    joint_formula P (fun t ↦ 2*d/(P t).length) g⟩

end
end GaussianEndpoint.Marginal
