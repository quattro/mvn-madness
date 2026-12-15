import GaussianEndpoint.InvariantForms
import GaussianEndpoint.InverseTower
import GaussianEndpoint.ElementarySteps

/-! Descent using two field embeddings. The second embedding agrees on
constants and has constant image. It need not commute with differentiation.
The field constructions required to apply the comparison are separate. -/

namespace GaussianEndpoint.FieldCopies

open IntermediateField KaehlerDifferential Submodule
open scoped Differential IntermediateField

variable {B E Z U : Type*} [Field B] [Field E] [Field Z] [Field U]
  [Algebra B E] [Algebra Z U]

/-- Apply a commutative square of ordinary field embeddings to an expansion
of a logarithmic difference. The base map is allowed to vary. -/
private theorem transport (f : E →+* U) (g : B →+* Z)
    (hf : ∀ x, f (algebraMap B E x) = algebraMap Z U (g x))
    {ι : Type*} (s : Finset ι) (a c : ι → E) (l u : E)
    (h : logDifference B l u = ∑ j ∈ s, a j • D B E (c j)) :
    logDifference Z (f l) (f u) = ∑ j ∈ s, f (a j) • D Z U (f (c j)) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (f.comp (algebraMap B E)).toAlgebra
  let : IsScalarTower B E U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower B Z U := IsScalarTower.of_algebraMap_eq hf
  have hm := congrArg (KaehlerDifferential.map B Z E U) h
  have sm (x : E) (v : Ω[U⁄Z]) : x • v = f x • v := (algebraMap_smul U x v).symm
  simp only [logDifference, logDifferential, map_sub, map_sum, map_smul,
    sm, map_inv₀, map_D] at hm
  exact hm

variable [CharZero B] [Differential B] [Differential E] [DifferentialAlgebra B E]

/-- Over a field generated up to algebraicity by constants, the logarithmic
difference has a finite expansion in differentials of constants with constant
coefficients. There is no assumption that these constants belong to B. -/
theorem expand (gen : ∀ x : E, IsAlgebraic (adjoin B {c : E | c′ = 0}) x)
    (l u : E) (hl : l′ = u′ / u) :
    ∃ (S : Set Ω[E⁄B]) (s : Finset S) (a c : S → E),
      (∀ j, (a j)′ = 0) ∧ (∀ j, (c j)′ = 0) ∧
      logDifference B l u = ∑ j ∈ s, a j • D B E (c j) := by
  classical
  let T := D B E '' {c : E | c′ = 0}
  have ht : span E T = ⊤ := by
    rw [← KaehlerDifferential.span_range_derivation B E]
    apply le_antisymm (span_mono (Set.image_subset_range _ _))
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact InvariantForms.differential_mem_span x _ (gen x)
  obtain ⟨S,sub,sp,ind⟩ := exists_linearIndependent E T
  rw [ht] at sp
  let b := Module.Basis.mk ind (by simpa using sp.ge)
  have each (i : S) : ∃ c : E, c′ = 0 ∧ b i = D B E c := by
    obtain ⟨c,hc,h⟩ := sub i.property
    exact ⟨c,hc,(Module.Basis.mk_apply ..).trans h.symm⟩
  choose c hc he using each
  have hb (i : S) : IsHorizontal (b i) := by
    rw [he]
    simpa [logDifference, logDifferential] using
      (isHorizontal_logDifference (k := B) (c i) 1 (by simp [hc]))
  let ω := logDifference B l u
  refine ⟨S,(b.repr ω).support,fun i ↦ b.coord i ω,c,
    InvariantForms.horizontal_coord_deriv b hb ω (isHorizontal_logDifference l u hl),hc,?_⟩
  have h := (b.linearCombination_repr ω).symm
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
  simp only [← he]
  exact h

variable [CharZero Z] [Differential Z] [Differential U] [DifferentialAlgebra Z U]

/-- Compare the two images over Z. Exact/logarithmic rigidity makes the
difference of the primitives algebraic. Differentiating removes the
constant copy, leaving the derivative in the relative algebraic closure. -/
theorem derivative_algebraic
    (gen : ∀ x : E, IsAlgebraic (adjoin B {c : E | c′ = 0}) x)
    (i σ : E →+* U) (p q : B →+* Z)
    (hi : ∀ x, i (algebraMap B E x) = algebraMap Z U (p x))
    (hσ : ∀ x, σ (algebraMap B E x) = algebraMap Z U (q x))
    (agree : ∀ x : E, x′ = 0 → i x = σ x)
    (di : ∀ x, (i x)′ = i x′) (dσ : ∀ x, (σ x)′ = 0)
    (l u : E) (hu : u ≠ 0) (hl : l′ = u′ / u) :
    IsAlgebraic Z (i l′) := by
  obtain ⟨S,s,a,c,ha,hc,h⟩ := expand gen l u hl
  have eq : logDifference Z (i l) (i u) = logDifference Z (σ l) (σ u) := by
    rw [transport i p hi s a c l u h, transport σ q hσ s a c l u h]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [agree _ (ha j),agree _ (hc j)]
  have alg := (InvariantForms.relative_changes (k := Z) (σ l) (σ u) (i l) (i u)
    ((map_ne_zero _).mpr hu) ((map_ne_zero _).mpr hu) eq).1
  simpa only [map_sub,di,dσ,sub_zero] using isAlgebraic_deriv alg

section Independence

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

omit [Differential U] in
theorem independent_adjoin_descent [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {ι : Type*} {y : ι → U} (ind : AlgebraicIndependent K y)
    {x : K} (hx : IsAlgebraic (adjoin k (Set.range y)) (algebraMap K U x)) : IsAlgebraic k x := by
  by_contra h
  have a : AlgebraicIndependent k (fun _ : Unit ↦ x) :=
    algebraicIndependent_unique_type_iff.mpr h
  have b : AlgebraicIndependent k (Sum.elim (fun _ : Unit ↦ algebraMap K U x)
      y) := by
    convert (a.sumElim_comp ind).comp _ (Equiv.sumComm Unit ι).injective using 1
    funext j
    cases j <;> rfl
  have tr : Transcendental (adjoin k (Set.range y)) (algebraMap K U x) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (algebraicIndependent_unique_type_iff.mp (AlgebraicIndependent.sumElim_iff.mp b).2)
  exact tr hx

omit [CharZero Z] [Differential Z] [Differential U] [DifferentialAlgebra Z U] in
/-- A transcendence basis of Z over k which stays independent over K
prevents any transcendental element of K from becoming algebraic over Z. -/
theorem independent_descent [Algebra k U] [Algebra k Z] [Algebra K U]
    [IsScalarTower k K U] [IsScalarTower k Z U]
    {ι : Type*} {t : ι → Z} (ht : IsTranscendenceBasis k t)
    (ind : AlgebraicIndependent K (algebraMap Z U ∘ t))
    {x : K} (hx : IsAlgebraic Z (algebraMap K U x)) : IsAlgebraic k x := by
  apply independent_adjoin_descent ind
  let f := IsScalarTower.toAlgHom k Z U
  let A := adjoin k (Set.range t)
  let : Algebra.IsAlgebraic A Z := ht.isAlgebraic_field
  have ha : IsAlgebraic A (algebraMap K U x) := hx.restrictScalars A
  have he : adjoin k (Set.range (algebraMap Z U ∘ t)) = A.map f := by
    rw [adjoin_map, Set.range_comp]
    rfl
  rw [he]
  exact (isAlgebraic_ringHom_iff_of_comp_eq (A.equivMap f) (RingHom.id U)
    Function.injective_id (by ext y; exact (IsScalarTower.algebraMap_apply A Z U y).symm)).mpr ha

end Independence

section Obstruction

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]
    [Differential k] [Differential K] [DifferentialAlgebra k K]
    [Differential.ContainConstants k K]

/-- In the original field, algebraicity of both derivatives suffices.
Pass to the relative algebraic closure of the base, adjoin the two
primitives, then recover the stationary ratio and hence the parameter. -/
theorem no_algebraic_log_derivatives (d : SpectralLogData k K)
    (hw : Transcendental k d.w) (hr : IsAlgebraic k⟮d.R⟯ d.w)
    (hx : IsAlgebraic k d.lX′) (hy : IsAlgebraic k d.lY′) : False := by
  have hY : Transcendental k d.Y := by
    apply reciprocalArgument_transcendental
    apply spectralRoot_transcendental d.s₀ d.s₂ d.p₀ d.p₁ d.p₂ d.w _ d.p₁_ne hw
    rw [← d.sum_eq, ← d.product_eq]; ring
  have yn : d.lY ≠ 0 := by
    intro h
    have dy := d.logY_deriv
    rw [h,map_zero,eq_comm,div_eq_zero_iff] at dy
    obtain ⟨c,hc⟩ := mem_range_of_deriv_eq_zero k (dy.resolve_right d.Y_ne)
    exact hY (hc ▸ isAlgebraic_algebraMap c)
  let A := algebraicClosure k K
  have hA : DifferentiallyClosed A := fun _ h ↦
    mem_algebraicClosure_iff.mpr (isAlgebraic_deriv (mem_algebraicClosure_iff.mp h))
  let := restrictedDifferential A hA
  let : DifferentialAlgebra A K := restrictedDifferential_algebra A hA
  let : Differential.ContainConstants A K := ⟨fun {x} h ↦ by
    obtain ⟨a,ha⟩ := mem_range_of_deriv_eq_zero k h
    exact ⟨algebraMap k A a,ha⟩⟩
  let F := (⊥ : IntermediateField A K)
  let G := (F⟮d.lX⟯).restrictScalars A
  let H := (G⟮d.lY⟯).restrictScalars A
  have tx : RankOneTower G := RankOneTower.base.primitive d.lX
    (mem_bot.mpr ⟨⟨_,mem_algebraicClosure_iff.mpr hx⟩,rfl⟩)
  have ty : RankOneTower H := tx.primitive d.lY
    (G.algebraMap_mem ⟨_,mem_algebraicClosure_iff.mpr hy⟩)
  have mx : d.lX ∈ G := mem_adjoin_simple_self F d.lX
  have mr : d.R ∈ H := by
    rw [show d.R = d.lX / d.lY from (eq_div_iff yn).mpr d.stationary.symm]
    exact div_mem (G⟮d.lY⟯.algebraMap_mem (⟨d.lX,mx⟩ : G)) (mem_adjoin_simple_self G _)
  apply transcendental_over_rank_one_tower (d.extendBase A) hw.algebraicClosure ty
  exact isAlgebraic_over_stage H (show IsAlgebraic H d.R from
    isAlgebraic_algebraMap (⟨d.R,mr⟩ : H)) (d.ratio_recovery_over A hr)

end Obstruction

end GaussianEndpoint.FieldCopies
