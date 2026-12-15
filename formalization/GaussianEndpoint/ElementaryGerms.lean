import GaussianEndpoint.DifferentialOrder
import GaussianEndpoint.Parameter
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Algebraic functions, exponentials, and local logarithm branches as
individual operations on the meromorphic germs of the endpoint parameter. -/
namespace GaussianEndpoint.MeromorphicGerm
open Filter IntermediateField
open scoped Topology Differential IntermediateField
noncomputable section

instance (a : ℝ) : Differential (RationalParameter a) :=
  restrictedDifferential _ (rationalParameter_closed a)
instance (a : ℝ) : DifferentialAlgebra (RationalParameter a) (At a) :=
  restrictedDifferential_algebra _ (rationalParameter_closed a)

/-- The exponential relation between two meromorphic germs. It also defines
a local logarithm in the reverse direction, including every branch. -/
def ExpGerm {a : ℝ} (x y : At a) : Prop :=
  ∃ (f : ℝ → ℂ) (hf : MeromorphicAt f a) (he : MeromorphicAt (Complex.exp ∘ f) a),
    x = of a f hf ∧ y = of a (Complex.exp ∘ f) he

theorem ExpGerm.derivative {a : ℝ} {x y : At a} (h : ExpGerm x y) :
    y ≠ 0 ∧ y′ = y*x′ := by
  obtain ⟨f,hf,he,rfl,rfl⟩ := h
  constructor
  · intro h
    have hz : (Complex.exp ∘ f) =ᶠ[𝓝[≠] a] 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
    obtain ⟨t,ht⟩ := hz.exists
    exact Complex.exp_ne_zero _ ht
  · apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt] with t ht
    exact ht.differentiableAt.hasDerivAt.cexp.deriv

variable {a : ℝ} {F : IntermediateField (RationalParameter a) (At a)} {x y : At a}

theorem adjoin_exp_germ (ht : RankOneTower F) (hx : x ∈ F) (h : ExpGerm x y) :
    RankOneTower ((F⟮y⟯).restrictScalars (RationalParameter a)) := by
  obtain ⟨hn,hd⟩ := h.derivative
  apply ht.exponential y hn
  rw [hd, mul_div_cancel_left₀ _ hn]
  exact ht.closed x hx

theorem adjoin_log_germ (ht : RankOneTower F) (hy : y ∈ F) (h : ExpGerm x y) :
    RankOneTower ((F⟮x⟯).restrictScalars (RationalParameter a)) := by
  obtain ⟨hn,hd⟩ := h.derivative
  apply ht.primitive
  rw [show x′ = y′/y by rw [hd, mul_div_cancel_left₀ _ hn]]
  exact div_mem (ht.closed y hy) hy

theorem adjoin_algebraic_germ (ht : RankOneTower F) (hx : IsAlgebraic F x) :
    RankOneTower ((F⟮x⟯).restrictScalars (RationalParameter a)) := by
  let G := (F⟮x⟯).restrictScalars (RationalParameter a)
  have inc : F ≤ G := fun z hz => F⟮x⟯.algebraMap_mem (⟨z,hz⟩ : F)
  apply ht.adjoin
  exact deriv_mem_of_separable inc (fun z hz => inc (ht.closed z hz))
    (mem_adjoin_simple_self F x) (PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral))

end
end GaussianEndpoint.MeromorphicGerm
