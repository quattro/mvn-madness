import GaussianEndpoint.ConstantIntersection
import GaussianEndpoint.AdmissibleTower

/-! Strong normality in a universal differential extension implies the
two-copy criterion in an arbitrary overfield. Only universality over F
for finitely differentially generated extensions is used. -/
namespace GaussianEndpoint.FieldCopies
open IntermediateField
open scoped Differential
noncomputable section
universe u v
variable {k F E : Type u} {U : Type v} [Field k] [Field F] [Field E] [Field U]
  [Algebra k F] [Algebra k E] [Algebra k U] [Differential F] [Differential E] [Differential U]

def DifferentialFG (k F : Type u) [Field k] [Field F] [Algebra k F] [Differential F] : Prop :=
  ∃ s : Set F, s.Finite ∧ ∀ S : IntermediateField k F,
    DifferentiallyClosed S → s ⊆ S → S = ⊤

/-- The universal extension property restricted to the base F. -/
def UniversalOver (F : Type u) (U : Type v) [Field F] [Field U] [Algebra F U]
    [Differential F] [Differential U] : Prop :=
  ∀ (M : Type u) [Field M] [Algebra F M] [Differential M] [DifferentialAlgebra F M],
    DifferentialFG F M → ∃ i : M →ₐ[F] U, ∀ a, (i a)′ = i a′

/-- Kolchin's definition with a fixed copy of F in U. The two inclusions
express equality of the fields after adjoining all constants of U. -/
structure StronglyNormalIn (k F : Type u) (U : Type v) [Field k] [Field F] [Field U]
    [Algebra k F] [Algebra k U] [Algebra F U] [Differential F] [Differential U] : Prop where
  differential : ∀ a : F, (algebraMap F U a)′ = algebraMap F U a′
  fg : DifferentialFG k F
  universal : UniversalOver F U
  strong : let incl := algebraMap F U
           ∀ σ : F →ₐ[k] U, (∀ a, (σ a)′ = σ a′) →
    (∀ a : F, a′ = 0 → σ a = algebraMap F U a) ∧
    (∀ a, σ a ∈ adjoin F {c : U | c′ = 0}) ∧
    (letI := σ.toRingHom.toAlgebra
     ∀ a, incl a ∈ adjoin F {c : U | c′ = 0})

omit [Algebra k U] [Differential F] in
private theorem restrict_constants (σ : F →ₐ[k] E) (i : E →+* U)
    (di : ∀ a, (i a)′ = i a′) (x : E)
    (hx : letI := (i.comp σ.toRingHom).toAlgebra
          i x ∈ adjoin F {c : U | c′ = 0}) :
    letI := σ.toRingHom.toAlgebra
    x ∈ adjoin F {c : E | c′ = 0} := by
  let := σ.toRingHom.toAlgebra
  let B := adjoin F {c : E | c′ = 0}
  let algEU := i.toAlgebra
  let diffEU : DifferentialAlgebra E U := ⟨di⟩
  let algBU : Algebra B U := (i.comp (algebraMap B E)).toAlgebra
  let tower : IsScalarTower B E U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hB (a : E) (ha : a′ = 0) : ∃ b : B, algebraMap B E b = a :=
    ⟨⟨a,subset_adjoin _ _ ha⟩,rfl⟩
  have mem : i x ∈ adjoin B {c : U | c′ = 0} := by
    let := (i.comp σ.toRingHom).toAlgebra
    have incl (y : U) (h : y ∈ adjoin F {c : U | c′ = 0}) :
        y ∈ adjoin B {c : U | c′ = 0} := by
      induction h using adjoin_induction with
      | mem _ h => exact subset_adjoin _ _ h
      | algebraMap a => exact (adjoin B {c : U | c′ = 0}).algebraMap_mem (algebraMap F B a)
      | add _ _ _ _ h g => exact add_mem h g
      | mul _ _ _ _ h g => exact mul_mem h g
      | inv _ _ h => exact inv_mem h
    exact incl _ hx
  obtain ⟨b,rfl⟩ := @constants_intersection B E U _ _ _ _ algEU algBU tower _ _ diffEU hB x mem
  exact b.property

theorem StronglyNormalIn.copies [Algebra F U] [IsScalarTower k F U]
    (h : StronglyNormalIn k F U) : ConstantCompositum k F := by
  intro E _ _ _ _ σ j dσ dj
  have ran (f : F →ₐ[k] E) (df : ∀ a, (f a)′ = f a′) :
      DifferentiallyClosed f.fieldRange := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a′,(df a).symm⟩
  let M := j.fieldRange ⊔ σ.fieldRange
  let := restrictedDifferential M (differentiallyClosed_sup (ran j dj) (ran σ dσ))
  let j' := j.codRestrict M.toSubalgebra
    (fun a ↦ (le_sup_left : j.fieldRange ≤ M) (show j a ∈ j.fieldRange from ⟨a,rfl⟩))
  let σ' := σ.codRestrict M.toSubalgebra
    (fun a ↦ (le_sup_right : σ.fieldRange ≤ M) (show σ a ∈ σ.fieldRange from ⟨a,rfl⟩))
  let := j'.toRingHom.toAlgebra
  let : IsScalarTower k F M := IsScalarTower.of_algebraMap_eq fun x ↦ (j'.commutes x).symm
  let : DifferentialAlgebra F M := ⟨fun a ↦ Subtype.ext (dj a)⟩
  have fg : DifferentialFG F M := by
    obtain ⟨s,fs,gen⟩ := h.fg
    refine ⟨σ' '' s,fs.image _,fun S hS sub ↦ ?_⟩
    let T := S.restrictScalars k
    have eq : T.comap σ' = ⊤ := by
      apply gen
      · intro a ha
        change σ' a′ ∈ S
        rw [← show (σ' a)′ = σ' a′ from Subtype.ext (dσ a)]
        exact hS _ ha
      · exact fun a ha ↦ sub ⟨a,ha,rfl⟩
    have all : M ≤ T.map M.val := by
      apply sup_le
      · rintro _ ⟨a,rfl⟩
        exact ⟨j' a,S.algebraMap_mem a,rfl⟩
      · rintro _ ⟨a,rfl⟩
        exact ⟨σ' a,show a ∈ T.comap σ' by rw [eq]; exact mem_top,rfl⟩
    apply top_unique
    intro a _
    obtain ⟨b,hb,e⟩ := all a.property
    exact (show b = a from Subtype.ext e) ▸ (show b ∈ S from hb)
  obtain ⟨i,di⟩ := h.universal M fg
  let τ := (i.restrictScalars k).comp σ'
  have dτ (a : F) : (τ a)′ = τ a′ := (di _).trans (congrArg i (Subtype.ext (dσ a)))
  intro a
  have mem := restrict_constants σ' i.toRingHom di (j' a) (by
    change i (algebraMap F M a) ∈ _
    rw [i.commutes]
    exact (h.strong τ dτ).2.2 a)
  let := σ.toRingHom.toAlgebra
  let := σ'.toRingHom.toAlgebra
  let D := adjoin F {c : E | c′ = 0}
  have map_mem (x : M) (hx : x ∈ adjoin F {c : M | c′ = 0}) : (x:E) ∈ D := by
    induction hx using adjoin_induction with
    | mem c hc => exact subset_adjoin _ _ (congrArg Subtype.val (show c′ = 0 from hc))
    | algebraMap c => exact D.algebraMap_mem c
    | add _ _ _ _ h g => exact add_mem h g
    | mul _ _ _ _ h g => exact mul_mem h g
    | inv _ _ h => exact inv_mem h
  exact map_mem _ mem

/-- A finitely generated strongly normal extension, given in its
universal differential field, is an admissible stage. -/
theorem Reach.stronglyNormal {B K : Type u} [Field B] [Field K] [Algebra B K]
    [Differential K] {A P Q : IntermediateField B K} (prev : Reach A P)
    (inc : P ≤ Q) (closed : DifferentiallyClosed Q) (U : Type v)
    [Field U] [Algebra P U] [Algebra Q U] [Differential U]
    (normal : letI := (inclusion inc).toRingHom.toAlgebra
              letI := restrictedDifferential Q closed
              IsScalarTower P Q U ∧ StronglyNormalIn P Q U) :
    Reach A Q := by
  let := (inclusion inc).toRingHom.toAlgebra
  let := restrictedDifferential Q closed
  let : IsScalarTower P Q U := normal.1
  exact .normal prev inc closed normal.2.copies

end
end GaussianEndpoint.FieldCopies
