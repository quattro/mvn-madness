import GaussianEndpoint.ConstantExtension
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Prescribe derivatives on an independent family. The rational function
field is a localization of the polynomial ring. Its algebraic closure is
formally smooth over that ring, so the dual-number assignment lifts. -/
namespace GaussianEndpoint.FieldCopies

open TrivSqZeroExt MvPolynomial
open scoped Differential nonZeroDivisors

universe u v

private theorem prescribe (E : Type u) [Field E] [Differential E] (ι : Type v)
    (R : Type*) [Field R] [Algebra E R] [Algebra (MvPolynomial ι E) R]
    [IsScalarTower E (MvPolynomial ι E) R]
    [Algebra.FormallySmooth (MvPolynomial ι E) R] (d : ι → R) :
    ∃ _ : Differential R, DifferentialAlgebra E R ∧
      ∀ j : ι, (algebraMap (MvPolynomial ι E) R (X j))′ = d j := by
  let f := algebraMap E R
  let m := algebraMap (MvPolynomial ι E) R
  let c : E →+* TrivSqZeroExt R R :=
    { toFun := fun x ↦ (f x, f x′)
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp
      map_add' := by intros; ext <;> simp <;> rfl
      map_mul' := by
        intro x y
        ext
        · exact map_mul f x y
        · change f (x*y)′ = f x * f y′ + f x′ * f y
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_comm (f y)] }
  let p := eval₂Hom c (fun j : ι ↦ (m (X j), d j))
  let π := (fstHom R R R).toRingHom
  have hm (a : E) : f a = m (C a) := IsScalarTower.algebraMap_apply E (MvPolynomial ι E) R a
  have hp : π.comp p = m := by
    ext a
    · change π (p (C a)) = m (C a)
      rw [show p (C a) = c a from eval₂Hom_C ..]
      exact hm a
    · rw [RingHom.comp_apply, show p (X a) = _ from eval₂Hom_X' c (fun j ↦ ((m (X j), d j) : TrivSqZeroExt R R)) a]
      rfl
  let := p.toAlgebra
  let proj : TrivSqZeroExt R R →ₐ[MvPolynomial ι E] R :=
    { π with commutes' := fun x ↦ DFunLike.congr_fun hp x }
  have surj : Function.Surjective proj := fun x ↦ ⟨inl x,rfl⟩
  have nil : IsNilpotent (RingHom.ker proj) := ⟨2,kerIdeal_sq R R⟩
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id _ R) proj surj nil
  have hfst (x : R) : (g x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ R) proj surj nil x
  have lift (x : MvPolynomial ι E) : g (m x) = p x := g.commutes x
  let D : Differential R := ⟨{
    toFun := fun x ↦ (g x).snd
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by simp
    leibniz' := by
      intro x y
      change (g (x*y)).snd = x * (g y).snd + y * (g x).snd
      rw [map_mul g, snd_mul, hfst, hfst]
      change x * (g y).snd + (g x).snd * y = x * (g y).snd + y * (g x).snd
      rw [mul_comm _ y] }⟩
  refine ⟨D, ⟨fun a ↦ ?_⟩, fun j ↦ ?_⟩
  · change (g (f a)).snd = f a′
    rw [hm, lift,
      show p (C a) = c a from eval₂Hom_C ..]
    rfl
  · change (g (m (X j))).snd = d j
    rw [lift]
    rw [show p (X j) = _ from eval₂Hom_X' c (fun k ↦ ((m (X k), d k) : TrivSqZeroExt R R)) j]
    rfl

/-- Choose the differential structure after choosing the independent
images. This permits prescribing derivatives that involve those images. -/
theorem fresh_family (E : Type u) [Field E] [CharZero E] [Differential E] (ι : Type v) :
    ∃ (U : Type (max u v)) (_ : Field U) (_ : Algebra E U) (_ : IsAlgClosed U) (y : ι → U),
      IsTranscendenceBasis E y ∧ ∀ d : ι → U, ∃ _ : Differential U,
        DifferentialAlgebra E U ∧ ∀ j, (y j)′ = d j := by
  let P := MvPolynomial ι E
  let R := FractionRing P
  let U := AlgebraicClosure R
  let : Algebra.FormallySmooth P R := Algebra.FormallySmooth.of_isLocalization P⁰
  let := Algebra.FormallyEtale.of_isSeparable R U
  let : Algebra.FormallySmooth P U := Algebra.FormallySmooth.comp P R U
  let : Algebra.IsAlgebraic P R := IsLocalization.isAlgebraic R P⁰
  let : FaithfulSMul P U := (faithfulSMul_iff_algebraMap_injective P U).mpr (by
    rw [IsScalarTower.algebraMap_eq P R U]
    exact (algebraMap R U).injective.comp (IsFractionRing.injective P R))
  let : Algebra.IsAlgebraic P U := Algebra.IsAlgebraic.trans P R U
  exact ⟨U,inferInstance,inferInstance,inferInstance,algebraMap P U ∘ X,
    (IsTranscendenceBasis.mvPolynomial ι E).algebraMap_comp, prescribe E ι U⟩

/-- Setting the assigned derivatives to zero gives independent constants. -/
theorem fresh_constants (E : Type u) [Field E] [CharZero E] [Differential E] (ι : Type v) :
    ∃ (U : Type (max u v)) (_ : Field U) (_ : Algebra E U) (_ : Differential U),
      IsAlgClosed U ∧ DifferentialAlgebra E U ∧
      ∃ y : ι → U, AlgebraicIndependent E y ∧ ∀ j, (y j)′ = 0 := by
  obtain ⟨U,_,_,_,y,hy,assign⟩ := fresh_family E ι
  obtain ⟨_,h,dy⟩ := assign (fun _ ↦ 0)
  exact ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,h,y,hy.1,dy⟩

end GaussianEndpoint.FieldCopies
