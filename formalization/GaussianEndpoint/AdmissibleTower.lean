import GaussianEndpoint.StronglyNormal
import GaussianEndpoint.MixedCompositum

/-! Differential towers with arbitrary starting subfield. This permits
both extending the coefficient field and combining independent outputs. -/
namespace GaussianEndpoint.FieldCopies

open IntermediateField Polynomial
open scoped Differential IntermediateField
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Differential K]

def NormalStep {F G : IntermediateField k K} (inc : F ≤ G)
    (closed : DifferentiallyClosed G) : Prop :=
  letI := (inclusion inc).toRingHom.toAlgebra
  letI := restrictedDifferential G closed
  ConstantCompositum F G

/-- Base change of the embedding criterion in the ambient differential field. -/
theorem NormalStep.sup {P F G : IntermediateField k K} (inc : F ≤ G)
    (hP : DifferentiallyClosed P) (hG : DifferentiallyClosed G) (n : NormalStep inc hG) :
    NormalStep (sup_le_sup_left inc P) (differentiallyClosed_sup hP hG) := by
  let A := P ⊔ F
  let B := P ⊔ G
  let := restrictedDifferential G hG
  let := restrictedDifferential B (differentiallyClosed_sup hP hG)
  let := (inclusion inc).toRingHom.toAlgebra
  let := (inclusion (show A ≤ B from sup_le_sup_left inc P)).toRingHom.toAlgebra
  intro U _ _ _ _ σ j hσ hj
  let f := inclusion (show F ≤ A from le_sup_right)
  let g := inclusion (show G ≤ B from le_sup_right)
  let := ((algebraMap A U).comp f.toRingHom).toAlgebra
  let res (m : B →ₐ[A] U) : G →ₐ[F] U :=
    { (m.toRingHom.comp g.toRingHom) with commutes' := fun a ↦ m.commutes (f a) }
  have h := n U (res σ) (res j) (fun x ↦ hσ (g x)) (fun x ↦ hj (g x))
  let := σ.toRingHom.toAlgebra
  let D := adjoin B {c : U | c′ = 0}
  let S : IntermediateField k B := {
    toSubalgebra := {
      carrier := {x | j x ∈ D}
      add_mem' := fun {x y} hx hy ↦ by change j (x+y) ∈ D; rw [map_add]; exact add_mem hx hy
      mul_mem' := fun {x y} hx hy ↦ by change j (x*y) ∈ D; rw [map_mul]; exact mul_mem hx hy
      zero_mem' := by change j 0 ∈ D; rw [map_zero]; exact zero_mem _
      one_mem' := by change j 1 ∈ D; rw [map_one]; exact one_mem _
      algebraMap_mem' := fun a ↦ by
        change j (algebraMap A B (algebraMap k A a)) ∈ D
        rw [j.commutes, ← σ.commutes]
        exact D.algebraMap_mem _ }
    inv_mem' := fun x hx ↦ by change j x⁻¹ ∈ D; rw [map_inv₀]; exact inv_mem hx }
  have all : B ≤ S.map B.val := by
    apply sup_le
    · intro x hx
      let a : A := ⟨x, (le_sup_left : P ≤ A) hx⟩
      refine ⟨algebraMap A B a, ?_, rfl⟩
      change j (algebraMap A B a) ∈ D
      rw [j.commutes, ← σ.commutes]
      exact D.algebraMap_mem _
    · intro x hx
      let v : G := ⟨x,hx⟩
      refine ⟨g v, ?_, rfl⟩
      let := (res σ).toRingHom.toAlgebra
      have incl (u : U) (hu : u ∈ adjoin G {c : U | c′ = 0}) : u ∈ D := by
        induction hu using adjoin_induction with
        | mem c hc => exact subset_adjoin _ _ hc
        | algebraMap a => exact D.algebraMap_mem (g a)
        | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
        | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
        | inv _ _ h₁ => exact inv_mem h₁
      exact incl _ (h v)
  intro x
  obtain ⟨y,hy,e⟩ := all x.property
  have : y = x := Subtype.ext e
  exact this ▸ (show j y ∈ D from hy)

/-- A finite sequence of rank-one, inverse-integral and normal steps,
starting at an arbitrary differential subfield of the common field. -/
inductive Reach (A : IntermediateField k K) : IntermediateField k K → Prop
  | base : Reach A A
  | rankOne {F G : IntermediateField k K} (previous : Reach A F) (inc : F ≤ G)
      (closed : DifferentiallyClosed G) (degree : RankOneStep inc) : Reach A G
  | inverse {F : IntermediateField k K} (previous : Reach A F)
      (closed : DifferentiallyClosed F) (T H : K) (p : F[X]) (b : F)
      (degree : 2 ≤ p.natDegree)
      (constant : letI := restrictedDifferential F closed; Differential.mapCoeffs p = 0)
      (hH : H ≠ 0) (hb : b ≠ 0) (dT : T′ = algebraMap F K b * H)
      (dH : H′ = algebraMap F K b * H^2 * aeval T p.derivative) :
      Reach A (F⟮T,H⟯.restrictScalars k)
  | normal {F G : IntermediateField k K} (previous : Reach A F) (inc : F ≤ G)
      (closed : DifferentiallyClosed G) (copies : NormalStep inc closed) : Reach A G

abbrev Admissible (F : IntermediateField k K) : Prop := Reach ⊥ F

variable {A F G P : IntermediateField k K}

theorem Reach.closed (ha : DifferentiallyClosed A)
    (tower : Reach A F) : DifferentiallyClosed F := by
  cases tower with
  | base => exact ha
  | normal _ _ closed _ => exact closed
  | rankOne _ _ closed _ => exact closed
  | @inverse F _ hF T H p b _ _ _ _ dT dH =>
    let := restrictedDifferential F hF
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F hF
    exact fun x hx ↦ inverse_field_closed T H b p dT dH x hx

theorem Reach.le (t : Reach A F) : A ≤ F := by
  induction t with
  | base => exact le_rfl
  | rankOne _ inc _ _ ih | normal _ inc _ _ ih => exact ih.trans inc
  | @inverse F _ _ x y _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (fun z hz ↦ (F⟮x,y⟯).algebraMap_mem (⟨z,hz⟩ : F))

theorem Reach.trans (t : Reach A F) (s : Reach F G) : Reach A G := by
  induction s with
  | base => exact t
  | rankOne _ i c h ih => exact .rankOne ih i c h
  | inverse _ c x y p b d k u v h g ih => exact .inverse ih c x y p b d k u v h g
  | normal _ i c h ih => exact .normal ih i c h

theorem of_small (t : RankOneInverseTower F) : Admissible F := by
  induction t with
  | base => exact .base
  | rankOne _ i c h ih => exact .rankOne ih i c h
  | inverse _ c x y p b d k u v h g ih => exact .inverse ih c x y p b d k u v h g

private theorem inverse_step_over_sup (ha : DifferentiallyClosed A)
    (prev : Reach A (P ⊔ F))
    (hF : DifferentiallyClosed F) (t u : K) (p : F[X]) (b : F)
    (degree : 2 ≤ p.natDegree)
    (constant : letI := restrictedDifferential F hF; Differential.mapCoeffs p = 0)
    (hu : u ≠ 0) (hb : b ≠ 0)
    (dt : t′ = algebraMap F K b*u) (du : u′ = algebraMap F K b*u^2*aeval t p.derivative) :
    Reach A (P ⊔ F⟮t,u⟯.restrictScalars k) := by
  let G := P ⊔ F
  have hG : DifferentiallyClosed G := prev.closed ha
  obtain ⟨q,c,d,hq,hc,ht,hu'⟩ :=
    inverse_equations_over le_sup_right hF hG t u p b degree constant hb dt du
  have nextTower := Reach.inverse prev hG t u q c d hq hu hc ht hu'
  simpa only [G, restrictScalars_adjoin_eq_sup, sup_assoc] using nextTower

theorem Reach.baseChange (hP : DifferentiallyClosed P) (t : Reach A F)
    (ha : DifferentiallyClosed A) : Reach (P ⊔ A) (P ⊔ F) := by
  induction t with
  | base => exact .base
  | rankOne _ i c h ih =>
    exact .rankOne ih (sup_le_sup_left i P) (differentiallyClosed_sup hP c) (rankOneStep_sup P i h)
  | inverse _ c x y p b d k u v h g ih =>
    exact inverse_step_over_sup (differentiallyClosed_sup hP ha) ih c x y p b d k u v h g
  | normal _ i c h ih =>
    exact .normal ih (sup_le_sup_left i P) _ (NormalStep.sup i hP c h)

variable [Differential k] [DifferentialAlgebra k K]

theorem Admissible.closed (t : Admissible F) : DifferentiallyClosed F :=
  Reach.closed (RankOneTower.closed RankOneTower.base) t

theorem Admissible.over (hP : DifferentiallyClosed P) (t : Admissible F) :
    Reach P (P ⊔ F) := by
  simpa only [sup_bot_eq] using Reach.baseChange hP t (RankOneTower.closed RankOneTower.base)

theorem Admissible.sup (l : Admissible P) (r : Admissible F) : Admissible (P ⊔ F) :=
  Reach.trans l (Admissible.over (Admissible.closed l) r)

/-- A single mixed tower contains the fields of any finite collection of
separately evaluated outputs. -/
theorem Admissible.finset_sup {ι : Type*} (s : Finset ι)
    (fields : ι → IntermediateField k K) (h : ∀ i ∈ s, Admissible (fields i)) :
    Admissible (s.sup fields) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .base
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact Admissible.sup (h i (Finset.mem_insert_self _ _)) (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

end
end GaussianEndpoint.FieldCopies
