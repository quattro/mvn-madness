import GaussianEndpoint.MeromorphicGerm
import GaussianEndpoint.DifferentialSubfield
import GaussianEndpoint.AlgebraicBase
import GaussianEndpoint.Tower

/-! The rational endpoint field and its relative algebraic closure in the
meromorphic germs. The derivation is differentiation in the endpoint variable. -/
namespace GaussianEndpoint.MeromorphicGerm
open IntermediateField
open scoped IntermediateField Differential
noncomputable section

abbrev RationalParameter (a : ℝ) := IntermediateField.adjoin ℂ ({coordinate a} : Set (At a))
abbrev Coefficients (a : ℝ) := (algebraicClosure (RationalParameter a) (At a)).restrictScalars ℂ

instance (a : ℝ) : CharZero (At a) := charZero_of_injective_algebraMap (algebraMap ℂ (At a)).injective

theorem parameter_transcendental (a : ℝ) : Transcendental ℂ (coordinate a) := by
  intro h
  have h₀ := derivation_zero_of_algebraic (derivation a) (coordinate a) h
  exact one_ne_zero ((derivation_coordinate a).symm.trans h₀)

theorem rationalParameter_closed (a : ℝ) : DifferentiallyClosed (RationalParameter a) := by
  intro x hx
  apply IntermediateField.adjoin_induction (motive := fun x _ => x′ ∈ RationalParameter a)
    (s := {coordinate a}) (x := x) (h := hx)
  · intro x hx
    subst x
    exact (derivation_coordinate a) ▸ (one_mem _)
  · intro c
    change derivation a (algebraMap ℂ (At a) c) ∈ _
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x hx hd
    rw [Derivation.leibniz_inv]
    simpa [smul_eq_mul] using mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) hd
  · intro x y hx hy dx dy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

theorem coefficients_closed (a : ℝ) : DifferentiallyClosed (Coefficients a) :=
  differentiallyClosed_algebraicClosure _ (rationalParameter_closed a)

instance (a : ℝ) : Differential (Coefficients a) := restrictedDifferential _ (coefficients_closed a)
instance (a : ℝ) : DifferentialAlgebra (Coefficients a) (At a) :=
  restrictedDifferential_algebra _ (coefficients_closed a)
instance (a : ℝ) : Differential.ContainConstants (Coefficients a) (At a) where
  mem_range_of_deriv_eq_zero := by
    intro x hx
    obtain ⟨c, rfl⟩ := constants x hx
    exact ⟨⟨_, (Coefficients a).algebraMap_mem c⟩, rfl⟩

/-- The algebraic base case for the actual germ field, before any tower steps. -/
theorem base_obstruction {a : ℝ} (d : SpectralLogData (Coefficients a) (At a))
    (hM : d.lY ≠ 0) : Transcendental (Coefficients a) d.w := by
  intro hw
  let B := Coefficients a
  let F := RationalParameter a
  letI : Algebra.IsAlgebraic B B⟮d.w⟯ := IntermediateField.isAlgebraic_adjoin_simple hw.isIntegral
  have alg (z : At a) (h : IsAlgebraic B⟮d.w⟯ z) : IsAlgebraic B z :=
    (isIntegral_trans (R := B) z h.isIntegral).isAlgebraic
  have ax := alg d.X d.X_algebraic
  have ay := alg d.Y d.Y_algebraic
  have ar := alg d.R d.R_algebraic
  have am : IsAlgebraic B d.lY := by
    rw [d.recover_logY]
    apply mem_algebraicClosure_iff.mp
    apply div_mem
    · apply sub_mem
      · exact div_mem (mem_algebraicClosure_iff.mpr (isAlgebraic_deriv ax)) (mem_algebraicClosure_iff.mpr ax)
      · exact mul_mem (mem_algebraicClosure_iff.mpr ar) (div_mem
          (mem_algebraicClosure_iff.mpr (isAlgebraic_deriv ay)) (mem_algebraicClosure_iff.mpr ay))
    · exact mem_algebraicClosure_iff.mpr (isAlgebraic_deriv ar)
  have al : IsAlgebraic B d.lX := d.stationary ▸ ar.mul am
  have down (z : At a) (h : IsAlgebraic B z) : IsAlgebraic F z :=
    (isIntegral_trans (R := RationalParameter a) z
      (show IsIntegral (algebraicClosure (RationalParameter a) (At a)) z from h.isIntegral)).isAlgebraic
  have h := no_algebraic_germs_of_varying_log_ratio (derivation a) (coordinate a)
    (derivation_coordinate a) d.X d.Y d.lX d.lY (down _ ax) (down _ ay) (down _ al)
    (down _ am) d.logX_deriv d.logY_deriv
  rw [(div_eq_iff hM).2 d.stationary] at h
  exact d.varying h

end
end GaussianEndpoint.MeromorphicGerm
