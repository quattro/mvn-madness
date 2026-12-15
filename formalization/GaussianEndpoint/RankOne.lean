import GaussianEndpoint.OneVariable
import GaussianEndpoint.Residues
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! The one-variable obstruction, stated using ordinary transcendence degree
and two local Laurent expansions. -/

namespace GaussianEndpoint

open HahnSeries
open scoped Differential IntermediateField

variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]

/-- A transcendental element exhausts the transcendence basis at rank one. -/
theorem separable_over_parameter [CharZero K] (w : K) (hw : Transcendental k w)
    (hdeg : Algebra.trdeg k K ≤ 1) : ∀ x : K, IsSeparable k⟮w⟯ x := by
  have hi : AlgebraicIndependent k (fun _ : Unit => w) :=
    algebraicIndependent_unique_type_iff.mpr hw
  have hb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using hdeg)
  have hr : Set.range (fun _ : Unit => w) = {w} := by ext; simp
  have : Algebra.IsAlgebraic k⟮w⟯ K := hr ▸ hb.isAlgebraic_field
  intro x
  exact Algebra.IsSeparable.isSeparable _ _

/-- If two spectral functions have independent order vectors, their two
logarithmic primitives cannot both occur in a field of transcendence degree
at most one with the same differential constants. -/
theorem no_two_logs_in_rank_one [CharZero K] [CharZero E]
    [Differential k] [Differential K] [DifferentialAlgebra k K]
    [Differential.ContainConstants k K]
    (w : K) (hw : Transcendental k w) (hdeg : Algebra.trdeg k K ≤ 1)
    (P Q : K →ₐ[k] E⟦ℤ⟧) (X Y : K) (hX : X ≠ 0) (hY : Y ≠ 0)
    (orders : (P X).order * (Q Y).order ≠ (P Y).order * (Q X).order) :
    ¬ ∃ lX lY : K, lX′ = X′ / X ∧ lY′ = Y′ / Y := by
  rintro ⟨lX, lY, hx, hy⟩
  have hs := separable_over_parameter w hw hdeg
  have : FiniteDimensional K Ω[K⁄k] := .of_fg_top <| by
    rw [← span_parameter_differential w hs]
    exact Submodule.fg_span_singleton _
  have htwo := two_le_finrank_of_independent_orders P Q lX X lY Y hX hY hx hy orders
  have hone := finrank_differentials_le_one w hs
  omega

end GaussianEndpoint
