import GaussianEndpoint.InverseStep
import GaussianEndpoint.AlgebraicBase
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The derivative of the fiber coordinate lies in the one-logarithm extension of
the algebraic spectral curve. -/
namespace GaussianEndpoint.SlopeField
open IntermediateField
open scoped Differential IntermediateField
noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

omit [CharZero k] in
/-- The algebraicity of one element over another is unchanged when computed in
an intermediate field containing both of them. -/
theorem simple_algebraic_iff (F : IntermediateField k K) (w z : F) :
    IsAlgebraic k⟮(w : K)⟯ (z : K) ↔ IsAlgebraic k⟮w⟯ z := by
  let e := (liftAlgEquiv k⟮w⟯).trans (equivOfEq (lift_adjoin_simple k F w))
  exact isAlgebraic_ringHom_iff_of_comp_eq e F.val F.val.injective (by ext; rfl)

private theorem independent_slope {T : Type*} [Field T] [Algebra k T]
    (δ : Derivation k T T) (w U V R L M : T)
    (hw : δ w = 1) (hs : L=R*M) (hL : δ L=δ U/U) (hM : δ M=δ V/V)
    (u : IsAlgebraic k⟮w⟯ U) (v : IsAlgebraic k⟮w⟯ V)
    (r : IsAlgebraic k⟮w⟯ R) (wr : IsAlgebraic k⟮R⟯ w) (vt : Transcendental k V) : False := by
  let : Differential k := ⟨0⟩
  let : Differential T := ⟨δ.restrictScalars ℤ⟩
  let : DifferentialAlgebra k T := ⟨fun z => (δ.map_algebraMap z).trans (map_zero _).symm⟩
  let A := (algebraicClosure k⟮w⟯ T).restrictScalars k
  have hW : w ∈ A := (algebraicClosure k⟮w⟯ T).algebraMap_mem (AdjoinSimple.gen k w)
  have hdW : w′ ∈ A := by change δ w ∈ A; rw [hw]; exact A.one_mem
  have derivA (z : T) (h : IsAlgebraic k⟮w⟯ z) : δ z ∈ A :=
    InverseStep.deriv_mem_over_parameter w z A hW hdW h (mem_algebraicClosure_iff.mpr h)
  have dr : δ R ≠ 0 := by
    intro hr
    have hz := derivation_zero_of_separable_simple δ R hr w
      (PerfectField.separable_of_irreducible (minpoly.irreducible wr.isIntegral))
    exact one_ne_zero (hw.symm.trans hz)
  have hm : M = (δ U / U - R * (δ V / V)) / δ R := by
    rw [hs, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hM] at hL
    exact (eq_div_iff dr).mpr (by linear_combination hL)
  have am : IsAlgebraic k⟮w⟯ M := by
    apply mem_algebraicClosure_iff.mp
    change M ∈ A
    rw [hm]
    exact A.div_mem (A.sub_mem (A.div_mem (derivA U u) (mem_algebraicClosure_iff.mpr u))
      (A.mul_mem (mem_algebraicClosure_iff.mpr r) (A.div_mem (derivA V v) (mem_algebraicClosure_iff.mpr v))))
      (derivA R r)
  apply vt (RationalLog.exact_dlog_algebraic M V ?_).2
  rw [differential_of_algebraic_function δ w hw am, differential_of_algebraic_function δ w hw v,
    smul_smul, hM, div_eq_mul_inv, mul_comm]

omit [CharZero k] in
private theorem separator (T : IntermediateField k K) (x : K) (hx : x ∉ T) :
    ∃ f : K →ₗ[T] T, f x = 1 ∧ ∀ y : T, f y = 0 := by
  let P := (Algebra.linearMap T K).range
  have hn : P.mkQ x ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨y,rfl⟩
    exact hx y.property
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one T hn
  refine ⟨φ.comp P.mkQ, hφ, ?_⟩
  intro y
  change φ (P.mkQ (y : K)) = 0
  rw [show P.mkQ (y : K) = 0 from (Submodule.Quotient.mk_eq_zero P).mpr ⟨y,rfl⟩, map_zero]

variable [Differential k] [Differential K] [DifferentialAlgebra k K]

private def separateDerivation (T : IntermediateField k K) (f : K →ₗ[T] T) (hz : ∀ y : T, f y = 0) :
    Derivation k T T where
  toFun x := f (x:K)′
  map_add' x y := by simp [map_add]
  map_one_eq_zero' := by simp
  map_smul' c x := by
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    rw [Derivation.leibniz, map_add, deriv_algebraMap]
    change f ((algebraMap k T c) • (x:K)′) + f (x • ((algebraMap k T c′ : T) : K)) = _
    rw [map_smul, map_smul, hz, smul_zero, add_zero]
    simp [Algebra.smul_def]
  leibniz' x y := by
    change f ((x:K)*(y:K))′ = _
    rw [Derivation.leibniz, map_add]
    change f (x • (y:K)′) + f (y • (x:K)′) = _
    rw [map_smul, map_smul]
    rfl

/-- The spectral logarithm equations force the actual endpoint slope to lie in
the algebraic curve field after adjoining a single logarithm. -/
theorem slope_mem (w U V R L M : K) (hs : L=R*M) (hL : L′=U′/U) (hM : M′=V′/V)
    (u : IsAlgebraic k⟮w⟯ U) (v : IsAlgebraic k⟮w⟯ V) (r : IsAlgebraic k⟮w⟯ R)
    (wr : IsAlgebraic k⟮R⟯ w) (vt : Transcendental k V) :
    w′ ∈ (algebraicClosure k⟮w⟯ K)⟮M⟯ := by
  let A := algebraicClosure k⟮w⟯ K
  let T := (A⟮M⟯.restrictScalars k⟮w⟯).restrictScalars k
  have inc (x : K) (h : x ∈ A) : x ∈ T := A⟮M⟯.algebraMap_mem (⟨x,h⟩ : A)
  let W : T := ⟨w, inc w (A.algebraMap_mem (AdjoinSimple.gen k w))⟩
  let X : T := ⟨U, inc U (mem_algebraicClosure_iff.mpr u)⟩
  let Y : T := ⟨V, inc V (mem_algebraicClosure_iff.mpr v)⟩
  let Q : T := ⟨R, inc R (mem_algebraicClosure_iff.mpr r)⟩
  let m : T := ⟨M, mem_adjoin_simple_self A M⟩
  let ℓ : T := Q*m
  by_contra hn
  obtain ⟨f,hn,hz⟩ := separator T w′ hn
  let δ := separateDerivation T f hz
  have logRule (a b : T) (h : (a:K)′ = (b:K)′/(b:K)) : δ a = δ b/b := by
    change f (a:K)′ = f (b:K)′ / b
    rw [h, div_eq_mul_inv, mul_comm]
    change f (b⁻¹ • (b:K)′) = _
    rw [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  exact independent_slope δ W X Y Q ℓ m hn rfl (logRule ℓ X (by change (R*M)′ = _; rw [← hs]; exact hL))
    (logRule m Y hM) ((simple_algebraic_iff T W X).mp u) ((simple_algebraic_iff T W Y).mp v)
    ((simple_algebraic_iff T W Q).mp r) ((simple_algebraic_iff T Q W).mp wr)
    (fun h => vt ((isAlgebraic_algHom_iff T.val T.val.injective).mpr h))

end
end GaussianEndpoint.SlopeField
