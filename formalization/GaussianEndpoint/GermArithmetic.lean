import GaussianEndpoint.MeromorphicGerm
import Mathlib.FieldTheory.AlgebraicClosure

/-! Pointwise real-valued representatives for arithmetic in subfields of the
complex meromorphic germs. Inversion uses the isolated-zero property. -/
namespace GaussianEndpoint.MeromorphicGerm
open Filter
open scoped Topology
noncomputable section

variable {a : ℝ}

/-- The real function represents an element of the specified intermediate field. -/
def RepresentsIn (F : IntermediateField ℂ (At a)) (f : ℝ → ℝ) : Prop :=
  ∃ x ∈ F, (x : At a).val = Germ.ofFun (fun t => (f t : ℂ))

namespace RepresentsIn
variable {F G : IntermediateField ℂ (At a)} {f g : ℝ → ℝ}

theorem of_mem {hf : AnalyticAt ℝ f a} (h : ofReal f hf ∈ F) : RepresentsIn F f :=
  ⟨_,h,rfl⟩

theorem mem (h : RepresentsIn F f) (hf : AnalyticAt ℝ f a) : ofReal f hf ∈ F := by
  obtain ⟨x, hx, he⟩ := h
  exact (show x = ofReal f hf from Subtype.ext he) ▸ hx

theorem mono (h : RepresentsIn F f) (le : F ≤ G) : RepresentsIn G f := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,le hx,he⟩

theorem congr (h : RepresentsIn F f) (he : f =ᶠ[𝓝 a] g) : RepresentsIn F g := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x,hx,h.trans (Germ.coe_eq.mpr ((he.filter_mono nhdsWithin_le_nhds).mono
    (fun _ h' => congrArg Complex.ofReal h')))⟩

theorem const (F : IntermediateField ℂ (At a)) (c : ℝ) : RepresentsIn F (fun _ => c) :=
  ⟨_,F.algebraMap_mem (c : ℂ),rfl⟩

theorem add (hf : RepresentsIn F f) (hg : RepresentsIn F g) :
    RepresentsIn F (fun t => f t + g t) := by
  obtain ⟨x,hx,fx⟩ := hf
  obtain ⟨y,hy,fy⟩ := hg
  refine ⟨x+y,add_mem hx hy,?_⟩
  change x.val+y.val = _
  rw [fx,fy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_add _ _).symm)

theorem sub (hf : RepresentsIn F f) (hg : RepresentsIn F g) :
    RepresentsIn F (fun t => f t - g t) := by
  obtain ⟨x,hx,fx⟩ := hf
  obtain ⟨y,hy,fy⟩ := hg
  refine ⟨x-y,sub_mem hx hy,?_⟩
  change x.val-y.val = _
  rw [fx,fy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_sub _ _).symm)

theorem mul (hf : RepresentsIn F f) (hg : RepresentsIn F g) :
    RepresentsIn F (fun t => f t * g t) := by
  obtain ⟨x,hx,fx⟩ := hf
  obtain ⟨y,hy,fy⟩ := hg
  refine ⟨x*y,mul_mem hx hy,?_⟩
  change x.val*y.val = _
  rw [fx,fy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_mul _ _).symm)

theorem pow (hf : RepresentsIn F f) (n : ℕ) : RepresentsIn F (fun t => f t ^ n) := by
  obtain ⟨x,hx,fx⟩ := hf
  refine ⟨x^n,pow_mem hx n,?_⟩
  change x.val^n = _
  rw [fx]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_pow _ _).symm)

theorem inv (hf : RepresentsIn F f) : RepresentsIn F (fun t => (f t)⁻¹) := by
  obtain ⟨x,hx,fx⟩ := hf
  let g := fun t => (f t : ℂ)
  have hg : MeromorphicAt g a := by
    obtain ⟨h,hm,he⟩ := x.property
    exact hm.congr (Germ.coe_eq.mp (he.trans fx))
  have hinv : (of a g⁻¹ hg.inv : At a) = x⁻¹ := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with hz | hn
    · have xz : x = 0 := Subtype.ext (fx.trans (Germ.coe_eq.mpr hz))
      rw [xz, inv_zero]
      exact Subtype.ext (Germ.coe_eq.mpr (hz.mono fun t ht => by simp [ht]))
    · apply eq_inv_of_mul_eq_one_left
      apply Subtype.ext
      change Germ.ofFun g⁻¹ * x.val = _
      rw [fx]
      exact Germ.coe_eq.mpr (hn.mono fun t ht => inv_mul_cancel₀ ht)
  use x⁻¹, inv_mem hx
  rw [← hinv]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_inv _).symm)

theorem div (hf : RepresentsIn F f) (hg : RepresentsIn F g) :
    RepresentsIn F (fun t => f t/g t) := by simpa [div_eq_mul_inv] using hf.mul hg.inv

end RepresentsIn
end
end GaussianEndpoint.MeromorphicGerm
