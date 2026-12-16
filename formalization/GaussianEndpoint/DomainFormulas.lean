import GaussianEndpoint.EndpointFormulas
import GaussianEndpoint.ManuscriptTower

/-! Definition 1.3 on endpoint domains. We test all nonconstant affine segments.
Each evaluation may have its own regular subinterval. Two consecutive
restrictions give a common subinterval for two independently evaluated samples. -/

namespace GaussianEndpoint.Domain
open Filter MeromorphicGerm
open scoped Topology
noncomputable section
universe u

variable {E ι κ : Type} [AddCommGroup E] [Module ℝ E]

/-- Theorem 4.1 for the three kinds of adjunction in Definition 1.3. -/
theorem minimizing_coordinate : MinimizingGermObstruction Tower.{u} := by
  obtain ⟨g,hg,g0,near⟩ := FieldCopies.all_witness
  refine ⟨g,hg,g0,?_⟩
  filter_upwards [near] with p hp he
  obtain ⟨unique,ha,obstruction⟩ := hp he
  refine ⟨unique,ha,?_⟩
  intro F tower
  obtain ⟨G,hG,inc⟩ := tower.cover
  let := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  let : IsScalarTower F G (At p.1) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (obstruction G hG).restrictScalars (algebraMap F G).injective

/-- A finite list of complex analytic branches may use a different tower for
each branch. Only the selected branch has to equal the real output. -/
def RegularAt (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ g : Fin n → ℝ → ℂ,
    (∀ i, ∃ (hg : AnalyticAt ℝ (g i) a) (F : IntermediateField (RationalParameter a) (At a)),
      Tower.{u} a F ∧ of a (g i) hg.meromorphicAt ∈ F) ∧
    ∀ᶠ t in 𝓝 a, ∃ i, g i t = (f t : ℂ)

/-- The imaginary part of a branch vanishes identically near the center or
is nonzero on a punctured neighborhood. In the latter case the branch
cannot supply a real output there, so we can replace it by zero. -/
private theorem real_entry {a : ℝ} {g : ℝ → ℂ} (hg : AnalyticAt ℝ g a)
    {F : IntermediateField (RationalParameter a) (At a)}
    (tower : FieldCopies.Admissible F) (mem : of a g hg.meromorphicAt ∈ F) :
    ∃ m : ScalarMenuEntry a, ∀ᶠ t in 𝓝[≠] a, ∀ x : ℝ, g t = (x : ℂ) → m.value t = x := by
  have hi : AnalyticAt ℝ (fun t => (g t).im) a := (Complex.imCLM.analyticAt _).comp hg
  rcases hi.meromorphicAt.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have rep : RepresentsIn (F.restrictScalars ℂ) (fun t => (g t).re) := by
      refine ⟨of a g hg.meromorphicAt,mem,Germ.coe_eq.mpr ?_⟩
      filter_upwards [hz] with t ht
      exact Complex.ext rfl ht
    refine ⟨⟨F,tower,fun t => (g t).re,rep⟩,Eventually.of_forall ?_⟩
    exact fun _ _ e => congrArg Complex.re e
  · refine ⟨⟨F,tower,fun _ => 0,RepresentsIn.const _ 0⟩,?_⟩
    filter_upwards [hn] with t ht
    exact fun _ e => (ht (congrArg Complex.im e)).elim

theorem RegularAt.hasScalarFormula {a : ℝ} {f : ℝ → ℝ} (h : RegularAt.{u} a f) :
    HasScalarFormula a f := by
  obtain ⟨n,g,branches,hs⟩ := h
  have entries (i : Fin n) : ∃ m : ScalarMenuEntry a,
      ∀ᶠ t in 𝓝[≠] a, ∀ x : ℝ, g i t = (x : ℂ) → m.value t = x := by
    obtain ⟨hg,_,tower,mem⟩ := branches i
    obtain ⟨_,allowed,sub⟩ := tower.cover
    exact real_entry hg allowed (sub mem)
  choose M hM using entries
  refine ⟨n,M,?_⟩
  filter_upwards [eventually_all.mpr hM, hs.filter_mono nhdsWithin_le_nhds] with t hm ht
  obtain ⟨i,hi⟩ := ht
  exact ⟨i,hm i _ hi⟩

/-- Test every open parameter interval in the domain. The smaller interval
may depend on the line and interval. Branches may vary with the center and
the coordinate. Values of the total function outside the domain play no role. -/
def AdmissibleOn (D : Set E) (f : E → ι → ℝ) : Prop :=
  ∀ L : ℝ → E, L 0 ≠ L 1 → (∀ t, L t = L 0 + t • (L 1 - L 0)) →
    ∀ l r : ℝ, l < r → (∀ t ∈ Set.Ioo l r, L t ∈ D) →
      ∃ l' r' : ℝ, l' < r' ∧ Set.Ioo l' r' ⊆ Set.Ioo l r ∧
        ∀ a ∈ Set.Ioo l' r', ∀ i, RegularAt.{u} a (fun t => f (L t) i)

abbrev AdmissibleScalarOn (D : Set E) (f : E → ℝ) : Prop :=
  AdmissibleOn.{u} D (fun x (_ : Unit) => f x)

/-- Fix the time before testing a segment. Use length one for a fraction
and the Fisher distance for an absolute arc length. -/
def AdmissibleEvaluatorOn (D : Set E) (length : E → ℝ) (f : E → ℝ → ι → ℝ) : Prop :=
  ∀ s : ℝ, AdmissibleOn.{u} {x | x ∈ D ∧ s ∈ Set.Icc 0 (length x)} (fun x => f x s)

variable {D D' : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
  {L : ℝ → E} {a : ℝ} {P : ℝ → Prop}

/-- In particular, every input coordinate is admissible on any domain.
An affine observable already belongs to the rational parameter field. -/
theorem admissible_affine (D : Set E) (p : E →ₗ[ℝ] ℝ) (c : ℝ) :
    AdmissibleScalarOn.{u} D (fun x => c + p x) := by
  intro L _ line l r lt _
  refine ⟨l,r,lt,Set.Subset.rfl,?_⟩
  intro a _ _
  let b := c + p (L 0)
  let m := p (L 1 - L 0)
  let g (t : ℝ) := b + t * m
  have hg : AnalyticAt ℝ g a := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have coord : RepresentsIn (RationalParameter a) id :=
    RepresentsIn.of_mem (hf := analyticAt_id)
      (IntermediateField.mem_adjoin_simple_self ℂ (coordinate a))
  have rep : RepresentsIn (RationalParameter a) g :=
    (RepresentsIn.const _ b).add (coord.mul (RepresentsIn.const _ m))
  refine ⟨1,fun _ t => (g t : ℂ),fun _ =>
    ⟨(Complex.ofRealCLM.analyticAt _).comp hg,⊥,.base,
      IntermediateField.mem_bot.mpr ⟨⟨_,rep.mem hg⟩,rfl⟩⟩,?_⟩
  refine Eventually.of_forall fun t => ⟨0,?_⟩
  change (g t : ℂ) = ((c + p (L t) : ℝ) : ℂ)
  rw [line t,map_add,map_smul,smul_eq_mul,← add_assoc]

theorem AdmissibleOn.mono (h : AdmissibleOn.{u} D f) (sub : D' ⊆ D) : AdmissibleOn.{u} D' f :=
  fun L ne line l r lt inside => h L ne line l r lt (fun t ht => sub (inside t ht))

/-- Any local property of the line persists on a regular subinterval.
The center of the initial neighborhood need not be regular. -/
theorem AdmissibleOn.regular_subinterval (h : AdmissibleOn.{u} D f) (hne : L 0 ≠ L 1)
    (hline : ∀ t, L t = L 0 + t • (L 1 - L 0))
    (hd : ∀ᶠ t in 𝓝 a, L t ∈ D) (hp : ∀ᶠ t in 𝓝 a, P t) :
    ∃ b, ∀ᶠ t in 𝓝 b, P t ∧ ∀ i, HasScalarFormula t (fun u => f (L u) i) := by
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hd.and hp)
  obtain ⟨u,v,lt,inside,reg⟩ := h L hne hline l r (hl.trans hr) (fun t ht => (sub ht).1)
  obtain ⟨b,hb⟩ := Set.nonempty_Ioo.mpr lt
  refine ⟨b, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hb] with t ht
  exact ⟨(sub (inside ht)).2,fun i => (reg t ht i).hasScalarFormula⟩

theorem AdmissibleOn.exists_center (h : AdmissibleOn.{u} D f) (hne : L 0 ≠ L 1)
    (hline : ∀ t, L t = L 0 + t • (L 1 - L 0))
    (hd : ∀ᶠ t in 𝓝 a, L t ∈ D) (hp : ∀ᶠ t in 𝓝 a, P t) :
    ∃ t, P t ∧ ∀ i, HasScalarFormula t (fun u => f (L u) i) := by
  obtain ⟨_,near⟩ := h.regular_subinterval hne hline hd hp
  exact near.exists

/-- After fixing two valid arc lengths the evaluations may use different
towers, branches and regular intervals. Restrict successively to align them. -/
theorem AdmissibleOn.exists_common_center (h : AdmissibleOn.{u} D f) (h' : AdmissibleOn.{u} D' g)
    (hne : L 0 ≠ L 1) (hline : ∀ t, L t = L 0 + t • (L 1 - L 0))
    (hd : ∀ᶠ t in 𝓝 a, L t ∈ D) (hd' : ∀ᶠ t in 𝓝 a, L t ∈ D') (hp : ∀ᶠ t in 𝓝 a, P t) :
    ∃ t, P t ∧ (∀ i, HasScalarFormula t (fun u => f (L u) i)) ∧
      (∀ j, HasScalarFormula t (fun u => g (L u) j)) := by
  obtain ⟨b,near⟩ := h.regular_subinterval hne hline hd (hd'.and hp)
  obtain ⟨t,⟨⟨_,ht⟩,hf⟩,hg⟩ :=
    h'.exists_center hne hline (near.mono fun _ h => h.1.1) near
  exact ⟨t,ht,hf,hg⟩

end
end GaussianEndpoint.Domain
