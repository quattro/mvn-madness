import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable

/-! Laurent expansion at infinity for a simple transcendental extension. -/
namespace GaussianEndpoint

open HahnSeries IntermediateField
open scoped IntermediateField

variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]

attribute [-instance] HahnSeries.powerSeriesAlgebra in
/-- Choose the local coordinate so that the generator is the inverse uniformizer. -/
theorem exists_simple_pole_embedding (z : K) (hz : Transcendental k z) :
    ∃ P : k⟮z⟯ →ₐ[k] E⟦ℤ⟧, (P (AdjoinSimple.gen k z)).order = -1 := by
  let u : E⟦ℤ⟧ := single (-1 : ℤ) (1 : E)
  let F := (ofPowerSeriesAlg (R := k) (Γ := ℤ) (A := E)).comp (Polynomial.coeToPowerSeries.algHom E)
  have hx : Transcendental k (single (1 : ℤ) (1 : E)) := by
    apply transcendental_iff_injective.mpr
    have he : Polynomial.aeval (single (1 : ℤ) (1 : E)) = F := by
      apply Polynomial.algHom_ext
      simp only [Polynomial.aeval_X, F, AlgHom.comp_apply, Polynomial.coeToPowerSeries.algHom_apply,
        Polynomial.coe_X, PowerSeries.map_X]
      exact (ofPowerSeries_X (Γ := ℤ) (R := E)).symm
    rw [he]
    intro a b h
    have hab := ofPowerSeries_injective h
    apply Polynomial.coe_injective k
    exact PowerSeries.map_injective _ (algebraMap k E).injective hab
  have hu : Transcendental k u := by
    intro h
    apply hx
    simpa [u, inv_single] using h.inv
  let f := ((RatFunc.algEquivOfTranscendental z hz).symm.trans
    (RatFunc.algEquivOfTranscendental u hu)).toAlgHom
  refine ⟨(k⟮u⟯.val).comp f, ?_⟩
  change (((RatFunc.algEquivOfTranscendental u hu)
    ((RatFunc.algEquivOfTranscendental z hz).symm (AdjoinSimple.gen k z))) : E⟦ℤ⟧).order = -1
  rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
  exact order_single one_ne_zero

end GaussianEndpoint
