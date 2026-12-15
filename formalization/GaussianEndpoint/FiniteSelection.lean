import GaussianEndpoint.GermArithmetic
import GaussianEndpoint.Parameter

/-! A finite pointwise choice of meromorphic branches cannot produce
an analytic scalar germ transcendental over every candidate field. -/
namespace GaussianEndpoint
open Filter MeromorphicGerm
open scoped Topology

/-- Each candidate may belong to a different field. On a single punctured
neighborhood all candidates differ from the target at every point, even if
the rule selecting a branch changes arbitrarily often. -/
theorem eventually_avoids_finite_branches {a : ℝ} {ι : Type*} [Finite ι]
    {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a)
    (F : ι → IntermediateField (RationalParameter a) (At a)) (g : ι → ℝ → ℝ)
    (ht : ∀ i, Transcendental (F i) (ofReal f hf))
    (hg : ∀ i, RepresentsIn ((F i).restrictScalars ℂ) (g i)) :
    ∀ᶠ t in 𝓝[≠] a, ∀ i, f t ≠ g i t := by
  apply eventually_all.mpr
  intro i
  obtain ⟨x,hx,hrep⟩ := hg i
  obtain ⟨v,hv,heq⟩ := x.property
  have he := Germ.coe_eq.mp (heq.trans hrep)
  let u := fun t => (f t : ℂ)
  have hu : MeromorphicAt u a := ((Complex.ofRealCLM.analyticAt _).comp hf).meromorphicAt
  rcases (hu.sub hv).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have eq : ofReal f hf = x := Subtype.ext ((Germ.coe_eq.mpr
      (hz.mono fun _ h => sub_eq_zero.mp h)).trans heq)
    have alg := isAlgebraic_algebraMap (R := F i) (A := At a) (x := (⟨x,hx⟩ : F i))
    exact ((ht i) (eq ▸ alg)).elim
  · filter_upwards [hn, he] with t hn he ht
    apply hn
    change (f t : ℂ) - v t = 0
    rw [he, ht, sub_self]

end GaussianEndpoint
