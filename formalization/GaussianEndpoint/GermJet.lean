import GaussianEndpoint.MeromorphicGerm

/-! Arithmetic of real representatives of meromorphic germs. -/
namespace GaussianEndpoint.GermJet
open Filter MeromorphicGerm
open scoped Topology
noncomputable section

def Rep {a : ℝ} (v : At a) (f : ℝ → ℝ) :=
  v.val = Germ.ofFun (fun t => (f t : ℂ))

variable {a : ℝ} {x y : At a} {f g : ℝ → ℝ}

theorem rep_add (hx : Rep x f) (hy : Rep y g) : Rep (x+y) (fun t => f t+g t) := by
  change x.val + y.val = _
  rw [hx,hy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_add _ _).symm)

theorem rep_sub (hx : Rep x f) (hy : Rep y g) : Rep (x-y) (fun t => f t-g t) := by
  change x.val - y.val = _
  rw [hx,hy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_sub _ _).symm)

theorem rep_mul (hx : Rep x f) (hy : Rep y g) : Rep (x*y) (fun t => f t*g t) := by
  change x.val * y.val = _
  rw [hx,hy]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_mul _ _).symm)

theorem rep_pow (hx : Rep x f) (n : ℕ) : Rep (x^n) (fun t => f t^n) := by
  change x.val ^ n = _
  rw [hx]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_pow _ _).symm)

theorem rep_nat (n : ℕ) : Rep (a := a) (n : At a) (fun _ => (n : ℝ)) := by
  have h : (algebraMap ℂ (At a)) (n : ℂ) = (n : At a) := map_natCast _ _
  rw [← h]
  change Germ.ofFun (fun _ => (n : ℂ)) = _
  simp

theorem rep_inv (hx : Rep x f) : Rep x⁻¹ (fun t => (f t)⁻¹) := by
  let z := fun t => (f t : ℂ)
  have hmer : MeromorphicAt z a := by
    obtain ⟨h,hm,he⟩ := x.property
    exact hm.congr (Germ.coe_eq.mp (he.trans hx))
  have hi : of a z⁻¹ hmer.inv = x⁻¹ := by
    rcases hmer.eventually_eq_zero_or_eventually_ne_zero with hz | hn
    · have xz : x = 0 := Subtype.ext (hx.trans (Germ.coe_eq.mpr hz))
      rw [xz, inv_zero]
      exact Subtype.ext (Germ.coe_eq.mpr (hz.mono fun _ h => by simp [h]))
    · apply eq_inv_of_mul_eq_one_left
      apply Subtype.ext
      change Germ.ofFun z⁻¹ * x.val = _
      rw [hx]
      exact Germ.coe_eq.mpr (hn.mono fun _ h => inv_mul_cancel₀ h)
  rw [← hi]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (Complex.ofReal_inv _).symm)

theorem rep_div (hx : Rep x f) (hy : Rep y g) : Rep (x/y) (fun t => f t/g t) := by
  simpa [div_eq_mul_inv] using rep_mul hx (rep_inv hy)

theorem rep_eq (hx : Rep x f) (hy : Rep y g) (h : f =ᶠ[𝓝 a] g) : x=y :=
  Subtype.ext (hx.trans ((Germ.coe_eq.mpr ((h.filter_mono nhdsWithin_le_nhds).mono
    (fun _ ht => congrArg Complex.ofReal ht))).trans hy.symm))

theorem rep_ne (hx : Rep x f) (h : ∀ᶠ t in 𝓝 a, f t ≠ 0) : x ≠ 0 := by
  intro h₀
  have he : (fun t => (f t : ℂ)) =ᶠ[𝓝[≠] a] 0 := Germ.coe_eq.mp (hx.symm.trans (congrArg Subtype.val h₀))
  obtain ⟨_, ht, ht'⟩ := (he.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ht' (Complex.ofReal_eq_zero.mp ht)

end
end GaussianEndpoint.GermJet
