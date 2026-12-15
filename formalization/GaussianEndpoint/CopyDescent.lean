import GaussianEndpoint.FieldCopies
import GaussianEndpoint.FreshConstants
import GaussianEndpoint.AlgebraicBase

/-! The logarithmic derivative descends up to algebraicity in any
extension generated up to algebraicity by constants. -/

namespace GaussianEndpoint.FieldCopies

open IntermediateField
open scoped Differential IntermediateField

def constantField (E : Type*) [Field E] [Differential E] : Subfield E where
  carrier := {x | x′ = 0}
  add_mem' := fun {x y} hx hy ↦ show (x+y)′ = 0 by rw [map_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx ↦ show (-x)′ = 0 by rw [map_neg, hx, neg_zero]
  mul_mem' := fun {x y} hx hy ↦ show (x*y)′ = 0 by
    rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  inv_mem' := fun {x} hx ↦ show (x⁻¹)′ = 0 by rw [Derivation.leibniz_inv, hx, smul_zero]
  zero_mem' := map_zero _
  one_mem' := Derivation.map_one_eq_zero _

private theorem closed_constants {L U : Type*} [Field L] [Field U] [Algebra L U]
    [CharZero U] [IsAlgClosed U] [Differential U]
    (V : IntermediateField L U) (hv : ∀ x : U, x ∈ V ↔ x′ = 0) : IsAlgClosed V := by
  let δ : Derivation V U U :=
    { toFun := Differential.deriv
      map_add' := map_add _
      map_one_eq_zero' := Derivation.map_one_eq_zero _
      leibniz' := Derivation.leibniz _
      map_smul' := by
        intro a b
        have da : (algebraMap V U a)′ = 0 := (hv a).mp a.property
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, da,
          smul_zero, add_zero, smul_eq_mul] }
  apply (IsAlgClosed.algebraicClosure_eq_bot_iff V U).mp
  apply bot_unique
  intro x hx
  exact mem_bot.mpr ⟨⟨x,(hv x).mpr
    (derivation_zero_of_algebraic δ x (mem_algebraicClosure_iff.mp hx))⟩,rfl⟩

variable {B E : Type*} [Field B] [Field E] [Algebra B E] [CharZero B]
  [Differential B] [Differential E] [DifferentialAlgebra B E]

omit [CharZero B] in
private theorem closed_adjoin {U ι : Type*} [Field U] [Algebra B U] [Differential U]
    [DifferentialAlgebra B U] (y : ι → U) (hy : ∀ j, (y j)′ = 0) :
    DifferentiallyClosed (adjoin B (Set.range y)) := by
  let A := adjoin B (Set.range y)
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; rw [hy]; exact zero_mem _
  | algebraMap a => rw [deriv_algebraMap]; exact A.algebraMap_mem _
  | add x y _ _ dx dy => rw [map_add]; exact add_mem dx dy
  | inv x hx dx =>
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) dx
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

/-- If E is algebraic over the compositum of B and the constants of E,
any logarithmic primitive in E has derivative algebraic over B.
The construction allows new constants and arbitrary transcendence degree. -/
theorem log_derivative_descent (gen : ∀ x : E, IsAlgebraic (adjoin B {c : E | c′ = 0}) x)
    (l u : E) (hu : u ≠ 0) (hl : l′ = u′ / u) : IsAlgebraic B l′ := by
  let C := constantField B
  let : Differential.ContainConstants C B := ⟨fun {x} h ↦ ⟨⟨x,h⟩,rfl⟩⟩
  have hc (a : C) : algebraMap C E a ∈ constantField E := by
    change (algebraMap B E (a:B))′ = 0
    rw [deriv_algebraMap, show (a:B)′ = 0 from a.property, map_zero]
  let L := (constantField E).toIntermediateField hc
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap B E).injective
  obtain ⟨ι,t,ht⟩ := exists_isTranscendenceBasis' C B
  obtain ⟨U,_,_,_,_,_,y,hy,dy⟩ := fresh_constants E ι
  let : Algebra B U := ((algebraMap E U).comp (algebraMap B E)).toAlgebra
  let : IsScalarTower B E U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : DifferentialAlgebra B U := ⟨fun b ↦ by
    change (algebraMap E U (algebraMap B E b))′ = algebraMap E U (algebraMap B E b′)
    rw [deriv_algebraMap,deriv_algebraMap]⟩
  let : CharZero U := charZero_of_injective_algebraMap (algebraMap E U).injective
  have hc' (a : L) : algebraMap L U a ∈ constantField U := by
    change (algebraMap E U (a:E))′ = 0
    rw [deriv_algebraMap, show (a:E)′ = 0 from a.property, map_zero]
  let V := (constantField U).toIntermediateField hc'
  let : IsAlgClosed V := closed_constants V (fun _ ↦ Iff.rfl)
  let v (j : ι) : V := ⟨y j, dy j⟩
  have hv : AlgebraicIndependent L v :=
    AlgebraicIndependent.of_comp V.val (hy.restrictScalars (algebraMap L E).injective)
  obtain ⟨s,hs⟩ := constant_copy L (fun _ ↦ Iff.rfl) gen ht hv
  let σ := (V.val.comp s).toRingHom
  have agree (a : E) (ha : a′ = 0) : algebraMap E U a = σ a :=
    ((V.val.comp s).commutes (⟨a,ha⟩ : L)).symm
  let A := adjoin B (Set.range y)
  let Z := algebraicClosure A U
  have hz : DifferentiallyClosed (Z.restrictScalars B) :=
    differentiallyClosed_algebraicClosure A (closed_adjoin y dy)
  let : Differential Z := restrictedDifferential (Z.restrictScalars B) hz
  let : DifferentialAlgebra Z U := ⟨fun _ ↦ rfl⟩
  have into (b : B) : σ (algebraMap B E b) ∈ Z := by
    apply mem_algebraicClosure_iff.mpr
    apply algebraic_image (σ.comp (algebraMap B E)) A (k := C) (s := Set.range t)
    · intro a
      change σ (algebraMap C E a) ∈ A
      rw [← agree _ (hc a)]
      exact A.algebraMap_mem (a:B)
    · rintro _ ⟨j,rfl⟩
      change (s (algebraMap B E (t j)) : U) ∈ A
      rw [hs]
      exact subset_adjoin _ _ ⟨j,rfl⟩
    exact ht.isAlgebraic_field.1 b
  let q : B →+* Z := (σ.comp (algebraMap B E)).codRestrict Z.toSubalgebra into
  have alg := derivative_algebraic gen (algebraMap E U) σ (algebraMap B Z) q
    (fun _ ↦ rfl) (fun _ ↦ rfl) agree (fun _ ↦ deriv_algebraMap _) (fun x ↦ (s x).property)
    l u hu hl
  exact independent_adjoin_descent hy (isIntegral_trans (R := A) _ alg.isIntegral).isAlgebraic

end GaussianEndpoint.FieldCopies
