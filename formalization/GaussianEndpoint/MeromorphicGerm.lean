import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Field.IsField
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Order.Filter.Germ.Basic

/-! Complex-valued meromorphic germs of the real endpoint parameter. We
identify functions agreeing on a punctured neighborhood, so poles and removable
singularities may use any representative value at the center. -/
namespace GaussianEndpoint.MeromorphicGerm
open Filter
open scoped Topology
noncomputable section

abbrev Ambient (a : ℝ) := Germ (𝓝[≠] a) ℂ

def ring (a : ℝ) : Subring (Ambient a) where
  carrier := {u | ∃ f : ℝ → ℂ, MeromorphicAt f a ∧ Germ.ofFun f = u}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f+g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f*g, hf.mul hg, rfl⟩
  zero_mem' := ⟨0, MeromorphicAt.const 0 a, rfl⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 a, rfl⟩

abbrev At (a : ℝ) := ↥(ring a)

def of (a : ℝ) (f : ℝ → ℂ) (hf : MeromorphicAt f a) : At a :=
  ⟨Germ.ofFun f, f, hf, rfl⟩

theorem of_eq {a : ℝ} {f g : ℝ → ℂ} {hf : MeromorphicAt f a} {hg : MeromorphicAt g a} :
    of a f hf = of a g hg ↔ f =ᶠ[𝓝[≠] a] g := Subtype.ext_iff.trans Germ.coe_eq

theorem field_property (a : ℝ) : IsField (At a) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨u, f, hf, rfl⟩ hu
    refine ⟨of a f⁻¹ hf.inv, Subtype.ext (Germ.coe_eq.mpr ?_)⟩
    apply (meromorphicOrderAt_ne_top_iff_mul_inv_eventuallyEq hf).1
    intro h
    apply hu
    exact Subtype.ext (Germ.coe_eq.mpr (meromorphicOrderAt_eq_top_iff.mp h))

instance (a : ℝ) : Field (At a) := (field_property a).toField

def constHom (a : ℝ) : ℂ →+* At a where
  toFun c := of a (fun _ => c) (.const c a)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance (a : ℝ) : Algebra ℂ (At a) := (constHom a).toAlgebra

private def germDeriv {a : ℝ} (u : Ambient a) : Ambient a :=
  u.liftOn (fun f => Germ.ofFun (deriv f)) (fun _ _ h => h.nhdsNE_deriv.germ_eq)

def derivative {a : ℝ} (u : At a) : At a :=
  ⟨germDeriv u.val, by
    obtain ⟨f, hf, he⟩ := u.property
    exact ⟨deriv f, hf.deriv, he ▸ rfl⟩⟩

@[simp] theorem derivative_of {a : ℝ} (f : ℝ → ℂ) (hf : MeromorphicAt f a) :
    derivative (of a f hf) = of a (deriv f) hf.deriv := rfl

private theorem of_surjective {a : ℝ} (u : At a) :
    ∃ (f : ℝ → ℂ) (hf : MeromorphicAt f a), of a f hf = u := by
  obtain ⟨f, hf, he⟩ := u.property
  exact ⟨f, hf, Subtype.ext he⟩

/-- Total differentiation of complex-valued endpoint germs, fixing the constants. -/
def derivation (a : ℝ) : Derivation ℂ (At a) (At a) where
  toFun := derivative
  map_add' := by
    intro u v
    obtain ⟨f, hf, rfl⟩ := of_surjective u
    obtain ⟨g, hg, rfl⟩ := of_surjective v
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t h₁ h₂
    exact deriv_add h₁.differentiableAt h₂.differentiableAt
  map_smul' := by
    intro c u
    obtain ⟨f, hf, rfl⟩ := of_surjective u
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt] with t ht
    exact deriv_const_mul c ht.differentiableAt
  map_one_eq_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun _ => deriv_const _ _
  leibniz' := by
    intro u v
    obtain ⟨f, hf, rfl⟩ := of_surjective u
    obtain ⟨g, hg, rfl⟩ := of_surjective v
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t h₁ h₂
    change deriv (f*g) t = f t * deriv g t + g t * deriv f t
    rw [deriv_mul h₁.differentiableAt h₂.differentiableAt]
    ring

/-- The constant field of the endpoint germ derivation is precisely the complex numbers.
Meromorphy identifies the constants obtained on the two sides of the puncture. -/
theorem constants {a : ℝ} (u : At a) (h : derivation a u = 0) :
    ∃ c : ℂ, algebraMap ℂ (At a) c = u := by
  obtain ⟨f, hf, rfl⟩ := of_surjective u
  have hzero : deriv f =ᶠ[𝓝[≠] a] 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
  have le : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  have hright : ∀ᶠ t in 𝓝[>] a, AnalyticAt ℝ f t ∧ deriv f t = 0 :=
    (hf.eventually_analyticAt.and hzero).filter_mono le
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hb hx).1.differentiableAt.differentiableWithinAt) (fun _ hx => (hb hx).2)
  have hi : ∀ᶠ x in 𝓝[>] a, x ∈ Set.Ioo a b := Ioo_mem_nhdsGT (show a < b from hab)
  have he : ∀ᶠ x in 𝓝[>] a, f x = c := hi.mono (fun x hx => hc x hx)
  refine ⟨c, ?_⟩
  change of a (fun _ => c) (.const c a) = of a f hf
  symm
  apply of_eq.mpr
  rcases (hf.sub (MeromorphicAt.const c a)).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · exact hz.mono (fun x hx => sub_eq_zero.mp hx)
  · obtain ⟨x, hbad, hx⟩ := ((hn.filter_mono le).and he).exists
    exact False.elim (hbad (sub_eq_zero.mpr hx))

instance (a : ℝ) : Differential (At a) := ⟨(derivation a).restrictScalars ℤ⟩

instance (a : ℝ) : Differential.ContainConstants ℂ (At a) where
  mem_range_of_deriv_eq_zero := constants _

/-- Embed a real-analytic scalar as a complex-valued meromorphic germ. -/
def ofReal {a : ℝ} (f : ℝ → ℝ) (hf : AnalyticAt ℝ f a) : At a :=
  of a (fun t => (f t : ℂ)) (((Complex.ofRealCLM.analyticAt _).comp hf).meromorphicAt)

theorem ofReal_eq {a : ℝ} {f g : ℝ → ℝ} {hf : AnalyticAt ℝ f a} {hg : AnalyticAt ℝ g a}
    (h : f =ᶠ[𝓝 a] g) : ofReal f hf = ofReal g hg := by
  apply of_eq.mpr
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht => congrArg Complex.ofReal ht

theorem ofReal_ne_zero {a : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a) (ha : f a ≠ 0) :
    ofReal f hf ≠ 0 := by
  intro hz
  have h : (fun t => (f t : ℂ)) =ᶠ[𝓝[≠] a] 0 := Germ.coe_eq.mp (congrArg Subtype.val hz)
  obtain ⟨t, ht, ht'⟩ := (h.and ((hf.continuousAt.eventually_ne ha).filter_mono nhdsWithin_le_nhds)).exists
  exact ht' (Complex.ofReal_eq_zero.mp ht)

theorem ofReal_mul {a : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    ofReal (f*g) (hf.mul hg) = ofReal f hf * ofReal g hg := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Eventually.of_forall fun t => Complex.ofReal_mul (f t) (g t))

theorem ofReal_div {a : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a)
    (h : g a ≠ 0) : ofReal (f/g) (hf.div hg h) = ofReal f hf / ofReal g hg := by
  apply (eq_div_iff (ofReal_ne_zero hg h)).mpr
  rw [← ofReal_mul]
  apply ofReal_eq
  exact (hg.continuousAt.eventually_ne h).mono fun t ht => div_mul_cancel₀ (f t) ht

theorem derivation_ofReal {a : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a) :
    derivation a (ofReal f hf) = ofReal (deriv f) hf.deriv := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact (hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono
    fun _ ht => ht.differentiableAt.hasDerivAt.ofReal_comp.deriv

def coordinate (a : ℝ) : At a := ofReal id analyticAt_id

@[simp] theorem derivation_coordinate (a : ℝ) : derivation a (coordinate a) = 1 := by
  apply Subtype.ext
  change Germ.ofFun (deriv (fun t : ℝ => (t : ℂ))) = Germ.ofFun (fun _ => (1 : ℂ))
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun t => by
    simpa using (hasDerivAt_id t).ofReal_comp.deriv

end
end GaussianEndpoint.MeromorphicGerm
