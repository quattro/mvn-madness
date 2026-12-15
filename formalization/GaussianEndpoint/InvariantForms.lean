import GaussianEndpoint.NormLog
import GaussianEndpoint.Residues
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski

/-! The invariant-form linear algebra at the end of the strongly normal
argument. The invariant basis is explicit in the hypotheses. -/

namespace GaussianEndpoint.InvariantForms

open Submodule IntermediateField
open scoped IntermediateField TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

/-- Linear combinations over k of exact forms and of logarithmic forms
have zero intersection. The scalar field here is essential. -/
theorem exact_log_disjoint (L M U V : K) :
    Disjoint (span k {KaehlerDifferential.D k K L, KaehlerDifferential.D k K M})
      (span k {U⁻¹ • KaehlerDifferential.D k K U, V⁻¹ • KaehlerDifferential.D k K V}) := by
  apply disjoint_def.mpr
  intro z he hl
  obtain ⟨a,b,hz⟩ := mem_span_pair.mp he
  obtain ⟨c,d,hw⟩ := mem_span_pair.mp hl
  let l := a • L + b • M
  have hex : KaehlerDifferential.D k K l = z := by simp [l, hz]
  have halg : IsAlgebraic k l := by
    apply RationalLog.algebraic_of_exact_eq_log_sum l (Finset.univ : Finset (Fin 2))
      ![c,d] ![U,V]
    rw [hex, ← hw, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      div_eq_mul_inv, mul_smul, algebraMap_smul]
  rw [← hex, (RationalLog.differential_zero_iff_algebraic l).mpr halg]

theorem relative_changes (l u l' u' : K) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : KaehlerDifferential.D k K l' - u'⁻¹ • KaehlerDifferential.D k K u' =
      KaehlerDifferential.D k K l - u⁻¹ • KaehlerDifferential.D k K u) :
    IsAlgebraic k (l'-l) ∧ IsAlgebraic k (u'/u) := by
  let D := KaehlerDifferential.D k K
  have hquot : (u'/u)⁻¹ • D (u'/u) = u'⁻¹ • D u' - u⁻¹ • D u := by
    rw [Derivation.leibniz_div, smul_smul, smul_sub, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  apply RationalLog.exact_dlog_algebraic
  rw [hquot, map_sub]
  linear_combination (norm := abel) h

/-- Translation invariance of a logarithmic difference forces its exact
and logarithmic summands to be invariant separately. -/
theorem separate_translates (σ : K ≃ₐ[k] K) (l u : K) (hu : u ≠ 0)
    (h : KaehlerDifferential.D k K (σ l) - (σ u)⁻¹ • KaehlerDifferential.D k K (σ u) =
      KaehlerDifferential.D k K l - u⁻¹ • KaehlerDifferential.D k K u) :
    KaehlerDifferential.D k K (σ l) = KaehlerDifferential.D k K l ∧
      (σ u)⁻¹ • KaehlerDifferential.D k K (σ u) = u⁻¹ • KaehlerDifferential.D k K u := by
  have ha := (relative_changes l u (σ l) (σ u) hu ((map_ne_zero σ).mpr hu) h).1
  have hzero := (RationalLog.differential_zero_iff_algebraic _).mpr ha
  rw [map_sub, sub_eq_zero] at hzero
  exact ⟨hzero, sub_right_injective (hzero ▸ h)⟩

/-- If the difference form descends to a finite Galois base, its
conjugates agree. Relative algebraic closedness of k then puts l and a
power of u in the base field. The exponent is the Galois group order. -/
theorem descend_conjugates {F : Type*} [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] [FiniteDimensional F K] [IsGalois F K] [IsAlgClosed k]
    (l u : K) (hu : u ≠ 0)
    (h : ∀ σ : K ≃ₐ[F] K, KaehlerDifferential.D k K (σ l) -
      (σ u)⁻¹ • KaehlerDifferential.D k K (σ u) =
      KaehlerDifferential.D k K l - u⁻¹ • KaehlerDifferential.D k K u) :
    ∃ l₀ u₀ : F, algebraMap F K l₀ = l ∧
      algebraMap F K u₀ = u ^ Fintype.card (K ≃ₐ[F] K) := by
  classical
  have hbase (x : K) (hx : IsAlgebraic k x) : ∃ a : F, algebraMap F K a = x := by
    rw [← mem_algebraicClosure_iff,
      IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K), IntermediateField.mem_bot] at hx
    obtain ⟨a,ha⟩ := hx
    exact ⟨algebraMap k F a, (IsScalarTower.algebraMap_apply k F K a).symm.trans ha⟩
  have hh (σ : K ≃ₐ[F] K) := relative_changes l u (σ l) (σ u) hu ((map_ne_zero σ).mpr hu) (h σ)
  choose c hc using fun σ ↦ hbase _ (hh σ).1
  choose d hd using fun σ ↦ hbase _ (hh σ).2
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let n := Fintype.card (K ≃ₐ[F] K)
  have hn : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hdu : ∏ σ : K ≃ₐ[F] K, σ u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ ↦ (map_ne_zero σ).mpr hu
  refine ⟨(Algebra.trace F K l - ∑ σ, c σ)/n, Algebra.norm F u/(∏ σ, d σ), ?_, ?_⟩
  · rw [map_div₀, map_sub, trace_eq_sum_automorphisms, map_sum, map_natCast, div_eq_iff hn]
    simp only [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    ring
  · rw [map_div₀, Algebra.norm_eq_prod_automorphisms, map_prod]
    simp only [hd, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    field_simp

omit [CharZero k] in
def conjugateDeriv (σ : K ≃ₐ[k] K) (δ : Derivation k K K) : Derivation k K K where
  toFun x := σ.symm (δ (σ x))
  map_add' := by intros; simp
  map_smul' := by intros; simp
  map_one_eq_zero' := by simp
  leibniz' := by intros; simp [Derivation.leibniz, smul_eq_mul]

omit [CharZero k] in
private theorem eval_conjugate {F : Type*} [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (σ : K ≃ₐ[F] K) (δ : Derivation k K K) (ω : Ω[K⁄k])
    (hω : ω ∈ span F (Set.range (fun a : F ↦ KaehlerDifferential.D k K (algebraMap F K a)))) :
    σ ((conjugateDeriv (σ.restrictScalars k) δ).liftKaehlerDifferential ω) =
      δ.liftKaehlerDifferential ω := by
  induction hω using span_induction with
  | mem w hw =>
    obtain ⟨x,rfl⟩ := hw
    simp [Derivation.liftKaehlerDifferential_comp_D, conjugateDeriv]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_smul, hx]

/-- A logarithmic difference defined over the base has all its Galois
translates equal. Thus its exact primitive and a power of its
multiplicative argument descend through a finite Galois extension. -/
theorem descend_of_form_from_base {F : Type*} [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] [FiniteDimensional F K] [IsGalois F K] [IsAlgClosed k]
    (l u : K) (hu : u ≠ 0)
    (hω : logDifference k l u ∈ span F (Set.range
      (fun a : F ↦ KaehlerDifferential.D k K (algebraMap F K a)))) :
    ∃ l₀ u₀ : F, algebraMap F K l₀ = l ∧
      algebraMap F K u₀ = u ^ Fintype.card (K ≃ₐ[F] K) := by
  apply descend_conjugates (k := k) l u hu
  intro σ
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [map_sub, sub_eq_zero]
  let δ := f.compDer (KaehlerDifferential.D k K)
  have he := eval_conjugate σ δ _ hω
  simp only [logDifference, logDifferential, map_sub, map_smul, smul_eq_mul,
    Derivation.liftKaehlerDifferential_comp_D, map_mul, map_inv₀] at he ⊢
  simpa [conjugateDeriv, δ] using he

omit [CharZero k] in
private theorem map_from_base {F N : Type*} [Field F] [Field N]
    [Algebra k F] [Algebra F K] [Algebra F N] [Algebra K N] [Algebra k N]
    [IsScalarTower k F K] [IsScalarTower k K N] [IsScalarTower F K N]
    (l u : K)
    (hω : logDifference k l u ∈ span F (Set.range
      (fun a : F ↦ KaehlerDifferential.D k K (algebraMap F K a)))) :
    logDifference k (algebraMap K N l) (algebraMap K N u) ∈
      span F (Set.range (fun a : F ↦ KaehlerDifferential.D k N (algebraMap F N a))) := by
  let φ := KaehlerDifferential.map k k K N
  let P := span F (Set.range (fun a : F ↦ KaehlerDifferential.D k N (algebraMap F N a)))
  have hP {z : Ω[K⁄k]} (hz : z ∈ span F (Set.range
      (fun a : F ↦ KaehlerDifferential.D k K (algebraMap F K a)))) : φ z ∈ P := by
    induction hz using span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact subset_span ⟨a,by simp only [φ, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply]⟩
    | zero => simp [P]
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul a x _ hx => simpa [LinearMap.map_smul_of_tower] using P.smul_mem a hx
  have h := hP hω
  change φ (KaehlerDifferential.D k K l - u⁻¹ • KaehlerDifferential.D k K u) ∈ P at h
  rw [map_sub,map_smul, ← algebraMap_smul N, map_inv₀] at h
  simpa only [φ, P, logDifference, logDifferential, KaehlerDifferential.map_D] using h

/-- Normal closure removes the Galois hypothesis. The positive
exponent may be the degree of the normal closure of K over F. -/
theorem descend_finite {F : Type*} [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] [FiniteDimensional F K] [IsAlgClosed k]
    (l u : K) (hu : u ≠ 0)
    (hω : logDifference k l u ∈ span F (Set.range
      (fun a : F ↦ KaehlerDifferential.D k K (algebraMap F K a)))) :
    ∃ (n : ℕ) (_ : n ≠ 0) (a v : F),
      algebraMap F K a = l ∧ algebraMap F K v = u ^ n := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let N := IntermediateField.normalClosure F K (AlgebraicClosure F)
  let j := IsAlgClosed.lift (M := AlgebraicClosure F) (R := F) (S := K)
  let σ : K →ₐ[F] N := j.codRestrict N.toSubalgebra (fun x ↦ j.fieldRange_le_normalClosure ⟨x,rfl⟩)
  let := σ.toRingHom.toAlgebra
  let := ((algebraMap F N).comp (algebraMap k F)).toAlgebra
  let : IsScalarTower k F N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F K N := IsScalarTower.of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  let : IsScalarTower k K N := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F K, ← IsScalarTower.algebraMap_apply F K N,
      ← IsScalarTower.algebraMap_apply k F N]
  have hN := map_from_base (N := N) l u hω
  obtain ⟨a,v,ha,hv⟩ := descend_of_form_from_base (F := F) (σ l) (σ u) ((map_ne_zero σ).mpr hu) hN
  refine ⟨Fintype.card (N ≃ₐ[F] N), Fintype.card_pos.ne', a, v, σ.injective ?_, σ.injective ?_⟩
  · exact (σ.commutes a).trans ha
  · exact (σ.commutes v).trans (hv.trans (map_pow σ _ _).symm)

section ScalarExtension

omit [CharZero k]

variable {M : Type*} [AddCommGroup M] [Module K M] [Module k M] [IsScalarTower k K M]

/-- If two sets of forms have base-field coordinates in the same basis,
disjointness of their spans survives extension of the scalar field.
Extend a separating projection by specifying it on the basis. -/
theorem disjoint_in_basis {ι : Type*} (b : Module.Basis ι K M) (P Q : Set M)
    (hp : P ⊆ span k (Set.range b)) (hq : Q ⊆ span k (Set.range b))
    (hd : Disjoint (span k P) (span k Q)) : Disjoint (span K P) (span K Q) := by
  let V := span k P
  obtain ⟨W, hW, hcomp⟩ := hd.symm.exists_isCompl
  let π := V.projection W hcomp.symm
  let π' : M →ₗ[K] M := b.constr K (fun i ↦ π (b i))
  have hagree : Set.EqOn (π'.restrictScalars k) π (span k (Set.range b)) := by
    apply LinearMap.eqOn_span'
    rintro _ ⟨i,rfl⟩
    exact b.constr_basis K _ i
  have hfix : Set.EqOn π' (LinearMap.id : M →ₗ[K] M) P := by
    intro x hx
    exact (hagree (hp hx)).trans (projection_apply_of_mem_left hcomp.symm (subset_span hx))
  have hkill : Set.EqOn π' (0 : M →ₗ[K] M) Q := by
    intro x hx
    exact (hagree (hq hx)).trans (projection_apply_of_mem_right hcomp.symm (hW (subset_span hx)))
  exact disjoint_def.mpr fun x hx hy ↦
    (LinearMap.eqOn_span hfix hx).symm.trans (LinearMap.eqOn_span hkill hy)

end ScalarExtension

/-- If w is algebraic over the field generated by S, its differential
lies in the K-span of the differentials of the generators. -/
theorem differential_mem_span (w : K) (S : Set K) (hw : IsAlgebraic (adjoin k S) w) :
    KaehlerDifferential.D k K w ∈ span K ((KaehlerDifferential.D k K) '' S) := by
  let A := adjoin k S
  let P := span K ((KaehlerDifferential.D k K) '' S)
  let δ := P.mkQ.compDer (KaehlerDifferential.D k K)
  have hA (a : A) : δ (a:K) = 0 := by
    apply adjoin_induction (motive := fun x _ ↦ δ x = 0) (s := S) (x := (a:K)) (h := a.property)
    · intro x hx
      exact (Quotient.mk_eq_zero P).mpr (subset_span ⟨x,hx,rfl⟩)
    · exact δ.map_algebraMap
    · intro x y _ _ hx hy
      rw [map_add,hx,hy,add_zero]
    · intro x _ hx
      simp [Derivation.leibniz_inv,hx]
    · intro x y _ _ hx hy
      simp [Derivation.leibniz,hx,hy]
  let D : Derivation A K (Ω[K⁄k] ⧸ P) :=
    { toFun := δ
      map_add' := δ.map_add
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz
      map_smul' := by
        intro a x
        rw [Algebra.smul_def, Derivation.leibniz]
        change (a:K) • δ x + x • δ (a:K) = a • δ x
        rw [hA, smul_zero, add_zero]
        rfl }
  have hs : IsSeparable A w := PerfectField.separable_of_irreducible (minpoly.irreducible hw.isIntegral)
  have hr := minpoly.aeval A w
  have hd := D.map_aeval (minpoly A w) w
  rw [hr,map_zero] at hd
  exact (Quotient.mk_eq_zero P).mp ((smul_eq_zero.mp hd.symm).resolve_left
    (hs.aeval_derivative_ne_zero hr))

/-- The two field recoveries contradict transcendence when their exact
and logarithmic forms have invariant coordinates in a common basis. -/
theorem gauge_obstruction {ι : Type*} (b : Module.Basis ι K Ω[K⁄k])
    (w L M U V : K) (hw : Transcendental k w)
    (hL : IsAlgebraic k⟮L,M⟯ w) (hU : IsAlgebraic k⟮U,V⟯ w)
    (hExact : ({KaehlerDifferential.D k K L, KaehlerDifferential.D k K M} : Set Ω[K⁄k]) ⊆
      span k (Set.range b))
    (hLog : ({U⁻¹ • KaehlerDifferential.D k K U, V⁻¹ • KaehlerDifferential.D k K V} : Set Ω[K⁄k])
      ⊆ span k (Set.range b)) : False := by
  let D := KaehlerDifferential.D k K
  let P : Set Ω[K⁄k] := {D L, D M}
  let Q : Set Ω[K⁄k] := {U⁻¹ • D U, V⁻¹ • D V}
  have ht : Disjoint (span K P) (span K Q) :=
    disjoint_in_basis b P Q hExact hLog (exact_log_disjoint L M U V)
  have h₁ : D w ∈ span K P := by
    simpa only [Set.image_insert_eq, Set.image_singleton, P,D] using differential_mem_span w {L,M} hL
  have hdlog (u : K) (hu : u⁻¹ • D u ∈ span K Q) : D u ∈ span K Q := by
    by_cases h : u=0
    · simp [h,D]
    · simpa [smul_smul,h] using (span K Q).smul_mem u hu
  have hin : D '' ({U,V} : Set K) ⊆ span K Q := by
    rintro _ ⟨u,(rfl|rfl),rfl⟩ <;> apply hdlog <;> apply subset_span <;> simp [Q]
  have h₂ := (span_le.mpr hin) (differential_mem_span w {U,V} hU)
  exact hw ((RationalLog.differential_zero_iff_algebraic w).mp (disjoint_def.mp ht _ h₁ h₂))

omit [CharZero k] in
private theorem mem_base_span {ι : Type*} (b : Module.Basis ι K Ω[K⁄k])
    (v : Ω[K⁄k]) (hc : ∀ i, ∃ a : k, algebraMap k K a = b.coord i v) :
    v ∈ span k (Set.range b) := by
  rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨a,ha⟩ := hc i
  change (b.coord i v) • b i ∈ _
  rw [← ha, algebraMap_smul]
  exact (span k (Set.range b)).smul_mem a (subset_span ⟨i,rfl⟩)

section Horizontal

open Differential
open scoped Differential

variable [Differential k] [Differential K] [DifferentialAlgebra k K]
  [Differential.ContainConstants k K]

omit [CharZero k] [Differential.ContainConstants k K] in
/-- In a horizontal basis, a horizontal form has constant coefficients.
The commutator of each coordinate derivation is zero because its
evaluations on the basis are derivatives of zeros and ones. -/
theorem horizontal_coord_deriv {ι : Type*} (b : Module.Basis ι K Ω[K⁄k])
    (hb : ∀ i, IsHorizontal (b i)) (ω : Ω[K⁄k]) (hω : IsHorizontal ω) (i : ι) :
    (b.coord i ω)′ = 0 := by
  classical
  let f := b.coord i
  let L := (relativeCommutator (f.compDer (KaehlerDifferential.D k K))).liftKaehlerDifferential
  have hzero : L = 0 := by
    apply b.ext
    intro j
    change L (b j) = 0
    rw [show L (b j) = (f (b j))′ from (hb j f).symm]
    by_cases hj : j=i
    · simp [f, Module.Basis.coord_apply, hj]
    · simp [f, Module.Basis.coord_apply, hj]
  calc
    _ = L ω := hω f
    _ = 0 := by rw [hzero]; rfl

omit [CharZero k] in
theorem horizontal_coefficients {ι : Type*} (b : Module.Basis ι K Ω[K⁄k])
    (hb : ∀ i, IsHorizontal (b i)) (ω : Ω[K⁄k]) (hω : IsHorizontal ω) (i : ι) :
    ∃ a : k, algebraMap k K a = b.coord i ω :=
  mem_range_of_deriv_eq_zero k (horizontal_coord_deriv b hb ω hω i)

/-- Equivariance of the coordinate derivations describes invariance of
the chosen coframe under a family of field automorphisms. It acts on
the exact and logarithmic terms by applying the automorphism to their
field arguments. -/
theorem invariant_log_coordinates {ι : Type*} (b : Module.Basis ι K Ω[K⁄k])
    (hb : ∀ i, IsHorizontal (b i)) (G : Set (K ≃ₐ[k] K))
    (hfixed : ∀ x : K, (∀ σ ∈ G, σ x = x) → ∃ a : k, algebraMap k K a = x)
    (heqv : ∀ σ ∈ G, ∀ i x, b.coord i (KaehlerDifferential.D k K (σ x)) =
      σ (b.coord i (KaehlerDifferential.D k K x)))
    (l u : K) (hu : u ≠ 0) (hl : l′ = u′/u) :
    KaehlerDifferential.D k K l ∈ span k (Set.range b) ∧
      u⁻¹ • KaehlerDifferential.D k K u ∈ span k (Set.range b) := by
  let D := KaehlerDifferential.D k K
  have hω := isHorizontal_logDifference (k := k) l u hl
  have htrans (σ : K ≃ₐ[k] K) (hg : σ ∈ G) :
      D (σ l) = D l ∧ (σ u)⁻¹ • D (σ u) = u⁻¹ • D u := by
    apply separate_translates σ l u hu
    apply b.repr.injective
    ext i
    change b.coord i (logDifference k (σ l) (σ u)) = b.coord i (logDifference k l u)
    obtain ⟨a,ha⟩ := horizontal_coefficients b hb _ hω i
    have hconst : σ (b.coord i (logDifference k l u)) = b.coord i (logDifference k l u) := by
      rw [← ha, σ.commutes]
    simpa only [logDifference, logDifferential, map_sub, map_smul, smul_eq_mul, heqv σ hg,
      map_inv₀, map_mul] using hconst
  constructor
  · apply mem_base_span
    intro i
    apply hfixed
    intro σ hg
    rw [← heqv σ hg, (htrans σ hg).1]
  · apply mem_base_span
    intro i
    apply hfixed
    intro σ hg
    have h := congrArg (b.coord i) (htrans σ hg).2
    simpa only [map_smul, smul_eq_mul, map_mul, map_inv₀, heqv σ hg, D] using h

/-- Two logarithmic primitives on a differential field with such an
invariant horizontal coframe cannot give the two algebraic recoveries
of a transcendental gauge. -/
theorem no_gauge_on_invariant_model {ι : Type*} (b : Module.Basis ι K Ω[K⁄k])
    (hb : ∀ i, IsHorizontal (b i)) (G : Set (K ≃ₐ[k] K))
    (hfixed : ∀ x : K, (∀ σ ∈ G, σ x = x) → ∃ a : k, algebraMap k K a = x)
    (heqv : ∀ σ ∈ G, ∀ i x, b.coord i (KaehlerDifferential.D k K (σ x)) =
      σ (b.coord i (KaehlerDifferential.D k K x)))
    (w L M U V : K) (hw : Transcendental k w) (hU : U≠0) (hV : V≠0)
    (hL : L′=U′/U) (hM : M′=V′/V)
    (h₁ : IsAlgebraic k⟮L,M⟯ w) (h₂ : IsAlgebraic k⟮U,V⟯ w) : False := by
  have a := invariant_log_coordinates b hb G hfixed heqv L U hU hL
  have c := invariant_log_coordinates b hb G hfixed heqv M V hV hM
  apply gauge_obstruction b w L M U V hw h₁ h₂ <;> rintro x (rfl|rfl)
  exacts [a.1, c.1, a.2, c.2]

section Pullback

variable {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  [Differential F] [DifferentialAlgebra k F] [DifferentialAlgebra F K]

omit [CharZero k] [Differential k] [Differential K] [DifferentialAlgebra k K]
  [Differential.ContainConstants k K] [Differential F] [DifferentialAlgebra k F]
  [DifferentialAlgebra F K] in
/-- A separable extension preserves a basis of relative one-forms.
Formal étaleness kills the two cotangent terms on either side of the
base-change map in the Jacobi--Zariski sequence. -/
theorem pullback_basis [Algebra.IsSeparable F K] {ι : Type*} (b : Module.Basis ι F Ω[F⁄k]) :
    ∃ B : Module.Basis ι K Ω[K⁄k], ∀ i, KaehlerDifferential.map k k F K (b i) = B i := by
  let := Algebra.FormallyEtale.of_isSeparable F K
  let g := KaehlerDifferential.mapBaseChange k F K
  have h₁ : Function.Injective g :=
    (LinearMap.injective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k F K)).mpr
      (Subsingleton.elim _ _)
  have h₂ : Function.Surjective g :=
    (LinearMap.surjective_iff_eq_zero_of_exact (KaehlerDifferential.exact_mapBaseChange_map k F K)).mpr
      (Subsingleton.elim _ _)
  let e := LinearEquiv.ofBijective g ⟨h₁,h₂⟩
  refine ⟨(b.baseChange K).map e, fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change _ = KaehlerDifferential.mapBaseChange k F K (1 ⊗ₜ[F] b i)
  rw [KaehlerDifferential.mapBaseChange_tmul,one_smul]

omit [CharZero k] [Differential.ContainConstants k K] in
private def LiePair (x y : Ω[K⁄k]) : Prop :=
  ∀ f : Ω[K⁄k] →ₗ[K] K, (f x)′ =
    (relativeCommutator (f.compDer (KaehlerDifferential.D k K))).liftKaehlerDifferential x + f y

omit [CharZero k] [Differential.ContainConstants k K] in
private theorem liePair_D (x : K) :
    LiePair (KaehlerDifferential.D k K x) (KaehlerDifferential.D k K x′) := by
  intro f
  rw [Derivation.liftKaehlerDifferential_comp_D]
  change (f (KaehlerDifferential.D k K x))′ =
    ((f (KaehlerDifferential.D k K x))′ - f (KaehlerDifferential.D k K x′)) + _
  abel

omit [CharZero k] [Differential.ContainConstants k K] in
private theorem liePair_add {x y z w : Ω[K⁄k]} (hx : LiePair x z) (hy : LiePair y w) :
    LiePair (x+y) (z+w) := by
  intro f
  simp only [map_add, hx f, hy f]
  abel

omit [CharZero k] [Differential.ContainConstants k K] in
private theorem liePair_smul (a : K) {x y : Ω[K⁄k]} (h : LiePair x y) :
    LiePair (a • x) (a′ • x + a • y) := by
  intro f
  simp only [map_smul, map_add, smul_eq_mul, Derivation.leibniz, h f]
  ring

omit [CharZero k] [Differential.ContainConstants k K] in
/-- The Lie derivative of a relative one-form commutes with pullback
between differential fields. In particular, a horizontal form remains
horizontal after arbitrary differential field extension. -/
theorem horizontal_map (w : Ω[F⁄k]) (hw : IsHorizontal w) :
    IsHorizontal (KaehlerDifferential.map k k F K w) := by
  let φ := KaehlerDifferential.map k k F K
  have hs (x : Ω[F⁄k]) : ∃ y, LiePair x y ∧ LiePair (φ x) (φ y) := by
    have hx : x ∈ span F (Set.range (KaehlerDifferential.D k F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      refine ⟨KaehlerDifferential.D k F a′,liePair_D a,?_⟩
      simpa only [φ,KaehlerDifferential.map_D,deriv_algebraMap] using liePair_D (k := k) (algebraMap F K a)
    | zero => exact ⟨0, fun _ ↦ by simp, by simp [LiePair]⟩
    | add x y _ _ hx hy =>
      obtain ⟨z,hz,hz'⟩ := hx
      obtain ⟨w,hw,hw'⟩ := hy
      exact ⟨z+w,liePair_add hz hw, by simpa using liePair_add hz' hw'⟩
    | smul a x _ hx =>
      obtain ⟨y,h,h'⟩ := hx
      refine ⟨a′ • x + a • y, liePair_smul a h,?_⟩
      simpa only [map_smul,map_add,algebraMap_smul,deriv_algebraMap] using
        liePair_smul (algebraMap F K a) h'
  obtain ⟨y,h,h'⟩ := hs w
  have hy : y=0 := (Module.forall_dual_apply_eq_zero_iff F _).mp fun f ↦ by
    have h₀ := h f
    rw [hw f] at h₀
    exact add_left_cancel (h₀.symm.trans (add_zero _).symm)
  intro f
  simpa only [hy,map_zero,add_zero] using h' f

omit [CharZero k] [Differential.ContainConstants k K] [Differential k] [DifferentialAlgebra k K]
  [DifferentialAlgebra k F] in
/-- Algebraic extensions introduce no new constants when the base
already contains the constants of F and is algebraically closed.
Differentiating the minimal polynomial of a constant kills every
coefficient, since a smaller-degree annihilator would result. -/
theorem constants_on_algebraic_cover [Algebra.IsAlgebraic F K] [IsAlgClosed k]
    [Differential.ContainConstants k F] : Differential.ContainConstants k K := by
  classical
  constructor
  intro x hx
  let p := minpoly F x
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hroot : Polynomial.aeval x (mapCoeffs p) = 0 := by
    simpa only [p, hx, mul_zero, add_zero, minpoly.aeval, map_zero] using (deriv_aeval_eq x p).symm
  have hzero : mapCoeffs p = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.dvd F x hroot)
    change (mapCoeffs p).degree < p.degree
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_mapCoeffs]
    rcases hm.eq_or_lt with rfl | ht
    · rw [hp.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ht,map_zero]
  have hf : p ∈ (Polynomial.mapRingHom (algebraMap k F)).range := by
    apply (Polynomial.mem_map_range _).mpr
    intro m
    apply mem_range_of_deriv_eq_zero k
    rw [← coeff_mapCoeffs, hzero, Polynomial.coeff_zero]
  obtain ⟨q,hq⟩ := hf
  change Polynomial.map _ q = p at hq
  have ha : IsAlgebraic k x := ⟨q, fun h ↦ hp.ne_zero (hq.symm.trans (h ▸ Polynomial.map_zero _)),
    by rw [← Polynomial.aeval_map_algebraMap F, hq]; exact minpoly.aeval F x⟩
  rwa [← mem_algebraicClosure_iff,
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K),
    IntermediateField.mem_bot] at ha

end Pullback

section Cover

variable {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  [Differential F] [DifferentialAlgebra k F] [DifferentialAlgebra F K]
  [Differential.ContainConstants k F]
  [FiniteDimensional F K] [IsAlgClosed k]

private theorem cover_coordinates {ι : Type*} (b : Module.Basis ι F Ω[F⁄k])
    (B : Module.Basis ι K Ω[K⁄k]) (hB : ∀ i, KaehlerDifferential.map k k F K (b i) = B i)
    (hb : ∀ i, IsHorizontal (b i)) (hh : ∀ i, IsHorizontal (B i))
    (G : Set (F ≃ₐ[k] F))
    (hfixed : ∀ x : F, (∀ σ ∈ G, σ x = x) → ∃ a : k, algebraMap k F a = x)
    (heqv : ∀ σ ∈ G, ∀ i x, b.coord i (KaehlerDifferential.D k F (σ x)) =
      σ (b.coord i (KaehlerDifferential.D k F x)))
    (l u : K) (hu : u ≠ 0) (hl : l′ = u′ / u) :
    KaehlerDifferential.D k K l ∈ span k (Set.range B) ∧
      u⁻¹ • KaehlerDifferential.D k K u ∈ span k (Set.range B) := by
  classical
  let φ := KaehlerDifferential.map k k F K
  let D := KaehlerDifferential.D k K
  let P := span F (Set.range (fun a : F ↦ D (algebraMap F K a)))
  have hP (z : Ω[F⁄k]) : φ z ∈ P := by
    have hz : z ∈ span F (Set.range (KaehlerDifferential.D k F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hz using span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact subset_span ⟨a,(KaehlerDifferential.map_D k k F K a).symm⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul a x _ hx => simpa using P.smul_mem a hx
  have hin : span k (Set.range B) ≤ P.restrictScalars k := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (hB i) ▸ hP (b i)
  have hω := isHorizontal_logDifference (k := k) l u hl
  have hdesc := hin (mem_base_span B _ (horizontal_coefficients B hh _ hω))
  obtain ⟨n,hn,a,v,ha,hv⟩ := descend_finite l u hu hdesc
  have hv' : v ≠ 0 := fun h ↦ (pow_ne_zero n hu) (hv.symm.trans (h ▸ map_zero _))
  have hrel : (n • a)′ = v′ / v := by
    change (n • a)′ = logDeriv v
    apply (algebraMap F K).injective
    rw [← deriv_algebraMap, ← logDeriv_algebraMap, map_nsmul, ha, hv, logDeriv_pow,
      map_nsmul, nsmul_eq_mul, hl]
    rfl
  obtain ⟨he,hm⟩ := invariant_log_coordinates b hb G hfixed heqv (n • a) v hv' hrel
  let W := span k (Set.range B)
  have pull {z : Ω[F⁄k]} (hz : z ∈ span k (Set.range b)) : φ z ∈ W := by
    induction hz using span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact (hB i).symm ▸ subset_span ⟨i,rfl⟩
    | zero => simp [W]
    | add x y _ _ hx hy => simpa using W.add_mem hx hy
    | smul a x _ hx => simpa [LinearMap.map_smul_of_tower] using W.smul_mem a hx
  have cancel {z : Ω[K⁄k]} (h : n • z ∈ W) : z ∈ W := by
    have hn' : (n:k) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h' : (n:k) • z ∈ W := by simpa only [Nat.cast_smul_eq_nsmul] using h
    simpa only [smul_smul, inv_mul_cancel₀ hn', one_smul] using W.smul_mem (n:k)⁻¹ h'
  constructor
  · apply cancel
    simpa only [φ, D, KaehlerDifferential.map_D, map_nsmul, ha] using pull he
  · apply cancel
    have h := pull hm
    rw [show φ (v⁻¹ • KaehlerDifferential.D k F v) =
      (u^n)⁻¹ • D (u^n) by
        rw [map_smul, ← algebraMap_smul K, map_inv₀, hv, KaehlerDifferential.map_D, hv]] at h
    obtain ⟨m,hnm⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hnm] at h ⊢
    rw [Derivation.leibniz_pow, Nat.succ_sub_one, smul_comm (u ^ (m+1))⁻¹ (m+1 : ℕ),
        smul_smul] at h
    have hc : (u^(m+1))⁻¹ * u^m = u⁻¹ := by rw [pow_succ]; field_simp
    rwa [hc] at h

omit [Differential.ContainConstants k K] in
/-- The invariant-form obstruction on a finite cover. The
translations and their fixed-field criterion are needed only downstairs.
Separability constructs the coframe upstairs and the Lie derivative preserves horizontality. -/
theorem no_gauge_on_invariant_cover {ι : Type*} (b : Module.Basis ι F Ω[F⁄k])
    (hb : ∀ i, IsHorizontal (b i)) (G : Set (F ≃ₐ[k] F))
    (hfixed : ∀ x : F, (∀ σ ∈ G, σ x = x) → ∃ a : k, algebraMap k F a = x)
    (heqv : ∀ σ ∈ G, ∀ i x, b.coord i (KaehlerDifferential.D k F (σ x)) =
      σ (b.coord i (KaehlerDifferential.D k F x)))
    (w L M U V : K) (hw : Transcendental k w) (hU : U≠0) (hV : V≠0)
    (hL : L′=U′/U) (hM : M′=V′/V)
    (h₁ : IsAlgebraic k⟮L,M⟯ w) (h₂ : IsAlgebraic k⟮U,V⟯ w) : False := by
  let : Differential.ContainConstants k K := constants_on_algebraic_cover (F := F)
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨B,hB⟩ := pullback_basis (K := K) b
  have hh (i : ι) : IsHorizontal (B i) := hB i ▸ horizontal_map (K := K) (b i) (hb i)
  have a := cover_coordinates b B hB hb hh G hfixed heqv L U hU hL
  have c := cover_coordinates b B hB hb hh G hfixed heqv M V hV hM
  apply gauge_obstruction B w L M U V hw h₁ h₂ <;> rintro x (rfl|rfl)
  exacts [a.1, c.1, a.2, c.2]

end Cover

end Horizontal

end GaussianEndpoint.InvariantForms
