import GaussianEndpoint.ElementarySteps
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! The lower bound on differential order. A putative algebraic first-order
equation for the minimizing coordinate would generate an allowed rank-one
differential field. -/
namespace GaussianEndpoint
open Polynomial IntermediateField
open scoped Differential IntermediateField
noncomputable section

variable {B H : Type*} [Field B] [Field H] [Algebra B H] [Differential H]

omit [Differential H] in
private theorem eval_mem_field (A : IntermediateField B H) {z : H} (hz : z ∈ A)
    (q : H[X]) (hq : ∀ i, q.coeff i ∈ A) : q.eval z ∈ A := by
  rw [eval_eq_sum, Polynomial.sum_def]
  exact A.sum_mem (fun i _ => mul_mem (hq i) (pow_mem hz i))

/-- Implicit differentiation with moving coefficients. The larger field need
only contain the derivatives of the coefficients of the minimal polynomial. -/
theorem deriv_mem_of_separable {F A : IntermediateField B H} (inc : F ≤ A)
    (closed : ∀ c ∈ F, c′ ∈ A) {z : H} (hz : z ∈ A) (hs : IsSeparable F z) : z′ ∈ A := by
  let p := minpoly F z
  let q := p.map (algebraMap F H)
  have hroot : q.eval z = 0 := (eval_map_algebraMap p z).trans (minpoly.aeval _ _)
  have hsep : q.derivative.eval z ≠ 0 := by
    rw [show q.derivative = p.derivative.map (algebraMap F H) from derivative_map _ _,
      eval_map_algebraMap]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hd := Differential.deriv_aeval_eq z q
  change (q.eval z)′ = (Differential.mapCoeffs q).eval z + q.derivative.eval z*z′ at hd
  rw [hroot, map_zero] at hd
  have hn : (Differential.mapCoeffs q).eval z ∈ A := by
    apply eval_mem_field A hz
    intro i
    rw [Differential.coeff_mapCoeffs, show q.coeff i = algebraMap F H (p.coeff i) from coeff_map ..]
    exact closed _ (p.coeff i).property
  have hd' : q.derivative.eval z ∈ A := by
    rw [show q.derivative = p.derivative.map (algebraMap F H) from derivative_map _ _]
    apply eval_mem_field A hz
    intro i
    rw [coeff_map]
    exact inc (p.derivative.coeff i).property
  have eqn : z′ = -(Differential.mapCoeffs q).eval z / q.derivative.eval z := by
    apply (eq_div_iff hsep).2
    linear_combination -hd
  exact eqn ▸ div_mem (neg_mem hn) hd'

variable [CharZero B] [Differential B] [DifferentialAlgebra B H]

/-- If z′ is algebraic over the simple field B(z), its relative algebraic
closure in the overfield is a single rank-one differential stage containing z. -/
theorem exists_rank_one_stage_of_first_order (z : H) (hd : IsAlgebraic B⟮z⟯ z′) :
    ∃ F : IntermediateField B H, RankOneTower F ∧ z ∈ F := by
  let S := B⟮z⟯
  let A := (algebraicClosure S H).restrictScalars B
  have inc : S ≤ A := fun x hx => (algebraicClosure S H).algebraMap_mem (⟨x,hx⟩ : S)
  have derivs : ∀ x ∈ S, x′ ∈ A := by
    intro x hx
    apply IntermediateField.adjoin_induction (motive := fun x _ => x′ ∈ A)
      (s := {z}) (x := x) (h := hx)
    · intro x h
      simpa [Set.mem_singleton_iff.mp h] using (show z′ ∈ A from mem_algebraicClosure_iff.mpr hd)
    · intro b
      rw [deriv_algebraMap]
      exact A.algebraMap_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro x hx dx
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem (inv_mem (inc hx)) 2)) dx
    · intro x y hx hy dx dy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (inc hx) dy) (mul_mem (inc hy) dx)
  have closed : DifferentiallyClosed A := by
    intro x hx
    have halg : IsAlgebraic S x := mem_algebraicClosure_iff.mp hx
    exact deriv_mem_of_separable inc derivs hx
      (PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral))
  refine ⟨A, RankOneTower.step .base bot_le closed ?_, inc (mem_adjoin_simple_self B z)⟩
  let F : IntermediateField B H := ⊥
  let : Algebra F A := (inclusion (bot_le : F ≤ A)).toRingHom.toAlgebra
  let : IsScalarTower B F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₁ := trdeg_add_eq B F (A := A)
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic B F), zero_add] at h₁
  have h₂ := trdeg_add_eq B S (A := algebraicClosure S H)
  rw [trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic S H), add_zero] at h₂
  change Algebra.trdeg F A ≤ 1
  rw [h₁]
  exact h₂ ▸ trdeg_simple_le_one z

end
end GaussianEndpoint
