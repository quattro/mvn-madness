import GaussianEndpoint.RationalLog
import GaussianEndpoint.AlgebraicDerivation
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-! The obstruction at infinity persists over every finite cover of the rational
function field. We pass to the normal closure to apply the norm to the logs. -/

namespace GaussianEndpoint.RationalLog

open Differential
open scoped Differential

variable {F L : Type*} [Field F] [Field L] [CharZero F] [Algebra F L]
  [Differential F] [Differential L] [DifferentialAlgebra F L] [FiniteDimensional F L]

/-- Trace of a logarithmic derivative is the logarithmic derivative of
the norm in a finite Galois extension. -/
theorem trace_logDeriv_galois [IsGalois F L] (u : L) :
    Algebra.trace F L (logDeriv u) = logDeriv (Algebra.norm F u) := by
  classical
  apply (algebraMap F L).injective
  rw [trace_eq_sum_automorphisms, ← logDeriv_algebraMap, Algebra.norm_eq_prod_automorphisms]
  by_cases hu : u=0
  · simp [hu]
  rw [logDeriv_prod _ _ _ (fun σ _ ↦ (map_ne_zero σ).mpr hu)]
  apply Finset.sum_congr rfl
  intro σ _
  simp [logDeriv, algEquiv_deriv']

/-- Taking a normal closure and summing over its conjugates descends a
pure logarithmic-derivative identity, with no added exact term. -/
theorem descend_pure_logs {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → L) (a : F)
    (h : ∑ i ∈ s, c i • logDeriv (u i) = algebraMap F L a) :
    ∃ (n : ℕ) (_ : 0 < n) (v : ι → F), ∑ i ∈ s, c i * logDeriv (v i) = n • a := by
  classical
  let N := IntermediateField.normalClosure F L (AlgebraicClosure F)
  let j := IsAlgClosed.lift (M := AlgebraicClosure F) (R := F) (S := L)
  let σ : L →ₐ[F] N := j.codRestrict N.toSubalgebra (fun x ↦ j.fieldRange_le_normalClosure ⟨x,rfl⟩)
  have hj (x : L) : σ (logDeriv x) = logDeriv (σ x) := by
    simp [logDeriv, algHom_deriv' σ σ.injective]
  have hn : ∑ i ∈ s, c i • logDeriv (σ (u i)) = algebraMap F N a := by
    simpa only [map_sum, map_smul, hj, AlgHom.commutes] using congrArg σ h
  refine ⟨Module.finrank F N, Module.finrank_pos, fun i ↦ Algebra.norm F (σ (u i)), ?_⟩
  simpa only [map_sum, map_smul, trace_logDeriv_galois, Algebra.trace_algebraMap,
    smul_eq_mul] using congrArg (Algebra.trace F N) hn

/-- The finite set of arguments of the logarithms lies in a finite
intermediate field, even when the full algebraic extension is infinite. -/
theorem descend_pure_logs_algebraic {T : Type*} [Field T] [Algebra F T]
    [Algebra.IsAlgebraic F T] [Differential T] [DifferentialAlgebra F T]
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → T) (a : F)
    (h : ∑ i ∈ s, c i • logDeriv (u i) = algebraMap F T a) :
    ∃ (n : ℕ) (_ : 0 < n) (v : ι → F), ∑ i ∈ s, c i * logDeriv (v i) = n • a := by
  classical
  let A := IntermediateField.adjoin F (s.image u : Set T)
  let v (i : ι) : A := if hi : i ∈ s then
    ⟨u i, IntermediateField.subset_adjoin F _ (Finset.mem_image_of_mem u hi)⟩ else 1
  apply descend_pure_logs s c v a
  apply A.val.injective
  change A.val (∑ i ∈ s, c i • logDeriv (v i)) = algebraMap F T a
  rw [map_sum, ← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  change c i • algebraMap A T (logDeriv (v i)) = _
  rw [← logDeriv_algebraMap]
  simp [v, hi]

noncomputable section Rational

variable {k : Type*} [Field k] [CharZero k]

/-- Equip k(X) with the ordinary formal derivative. -/
@[instance_reducible]
noncomputable def rationalDifferential (k : Type*) [Field k] : Differential (RatFunc k) := by
  letI : Algebra ℤ (RatFunc k) := Ring.toIntAlgebra _
  exact ⟨{ toFun := derivation k
           map_add' := map_add _
           map_smul' := by intro n x; exact map_zsmul (derivation k).toAddMonoidHom n x
           map_one_eq_zero' := (derivation k).map_one_eq_zero
           leibniz' := (derivation k).leibniz }⟩

local instance : Differential (RatFunc k) := rationalDifferential k

/-- No nonzero constant on an algebraic extension of k(X) is a constant-linear
combination of logarithmic derivatives with respect to X. -/
theorem algebraic_cover_log_sum {T : Type*} [Field T] [Algebra (RatFunc k) T]
    [Algebra.IsAlgebraic (RatFunc k) T] [Differential T] [DifferentialAlgebra (RatFunc k) T]
    {ι : Type*} (s : Finset ι) (c : ι → k) (u : ι → T) (a : k)
    (he : ∑ i ∈ s, RatFunc.C (c i) • logDeriv (u i) = algebraMap (RatFunc k) T (RatFunc.C a)) :
    a = 0 := by
  obtain ⟨n, hn, v, hv⟩ := descend_pure_logs_algebraic s (fun i ↦ RatFunc.C (c i)) u (RatFunc.C a) he
  have hlog (z : RatFunc k) : logDeriv z = derivation k z / z := rfl
  have hv' : ∑ i ∈ s, c i • (derivation k (v i) / v i) = RatFunc.C ((n:k)*a) := by
    simpa only [RatFunc.smul_eq_C_mul, map_mul, map_natCast, nsmul_eq_mul, hlog] using hv
  exact (mul_eq_zero.mp (log_sum_eq_constant s c v _ hv')).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Over an algebraic extension of k(X), the exact relative differential dX
cannot be expressed as a constant-linear combination of logarithmic
differentials. The statement has no assumption about a chosen derivation
on the extension. -/
theorem dX_not_span_logarithmic {T : Type*} [Field T] [Algebra (RatFunc k) T] [Algebra k T]
    [IsScalarTower k (RatFunc k) T] [Algebra.IsAlgebraic (RatFunc k) T]
    {ι : Type*} (s : Finset ι) (c : ι → k) (u : ι → T) :
    (∑ i ∈ s, (algebraMap k T (c i) / u i) • KaehlerDifferential.D k T (u i)) ≠
      KaehlerDifferential.D k T (algebraMap (RatFunc k) T RatFunc.X) := by
  let := AlgebraicDerivation.extended (RatFunc k) (L := T)
  let : DifferentialAlgebra (RatFunc k) T := AlgebraicDerivation.extended_algebra _
  have hconst (b : k) : (algebraMap k T b)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) T, deriv_algebraMap]
    change algebraMap (RatFunc k) T (derivation k (algebraMap k (RatFunc k) b)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  let δ : Derivation k T T :=
    { toFun := Differential.deriv
      map_add' := map_add _
      map_smul' := by
        intro b v
        rw [Algebra.smul_def, Derivation.leibniz, hconst, smul_zero, add_zero]
        simp [Algebra.smul_def]
      leibniz' := Differential.deriv.leibniz
      map_one_eq_zero' := Differential.deriv.map_one_eq_zero }
  have hX : δ (algebraMap (RatFunc k) T RatFunc.X) = 1 := by
    change (algebraMap (RatFunc k) T RatFunc.X)′ = 1
    rw [deriv_algebraMap]
    change algebraMap (RatFunc k) T (derivation k RatFunc.X) = 1
    rw [derivation_X, map_one]
  intro h
  have he := congrArg δ.liftKaehlerDifferential h
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, hX, smul_eq_mul] at he
  apply one_ne_zero (algebraic_cover_log_sum s c u 1 ?_)
  rw [map_one, map_one]
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  change _ * ((u i)′ / u i) = (_ / _) * (u i)′
  ring

open scoped IntermediateField

/-- One-variable exact/log rigidity without a preassigned rational
parameter structure on the extension. -/
theorem dv_not_span_logarithmic {T : Type*} [Field T] [Algebra k T]
    (v : T) (hv : Transcendental k v) [Algebra.IsAlgebraic k⟮v⟯ T]
    {ι : Type*} (s : Finset ι) (c : ι → k) (u : ι → T) :
    (∑ i ∈ s, (algebraMap k T (c i) / u i) • KaehlerDifferential.D k T (u i)) ≠
      KaehlerDifferential.D k T v := by
  let e := RatFunc.algEquivOfTranscendental v hv
  let f := k⟮v⟯.val.comp e.toAlgHom
  let : Algebra (RatFunc k) k⟮v⟯ := e.toRingHom.toAlgebra
  let : Algebra (RatFunc k) T := f.toRingHom.toAlgebra
  let : IsScalarTower (RatFunc k) k⟮v⟯ T := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k (RatFunc k) T := IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  let : FiniteDimensional (RatFunc k) k⟮v⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮v⟯) e.surjective
  let : Algebra.IsAlgebraic (RatFunc k) T := Algebra.IsAlgebraic.trans (RatFunc k) k⟮v⟯ T
  have hparam : algebraMap (RatFunc k) T RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v hv
  rw [← hparam]
  exact dX_not_span_logarithmic s c u

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Exact/log rigidity in any field extension of characteristic zero. A
transcendence basis containing v gives the coefficient field generated by
the other basis elements. The transfer to this coefficient field preserves
the logarithmic relation. -/
theorem algebraic_of_exact_eq_log_sum {T : Type*} [Field T] [Algebra k T]
    (v : T) {ι : Type*} (s : Finset ι) (c : ι → k) (u : ι → T)
    (he : (∑ i ∈ s, (algebraMap k T (c i) / u i) • KaehlerDifferential.D k T (u i)) =
      KaehlerDifferential.D k T v) : IsAlgebraic k v := by
  classical
  by_contra hv
  have hi : AlgebraicIndepOn k id ({v} : Set T) :=
    (algebraicIndependent_singleton_iff (⟨v,rfl⟩ : ({v} : Set T))).mpr hv
  obtain ⟨B, hb, hB⟩ := exists_isTranscendenceBasis_superset hi
  let b : B := ⟨v,hb (Set.mem_singleton v)⟩
  let S : Set T := (Subtype.val : B → T) '' ({b} : Set B)ᶜ
  let K₀ := IntermediateField.adjoin k S
  have hind : Transcendental (Algebra.adjoin k S) v :=
    hB.1.transcendental_adjoin (i := b) (s := {b}ᶜ) (by simp)
  have h₀ : Transcendental K₀ v := hind.extendScalars K₀
  have hunion : S ∪ {v} = Set.range (Subtype.val : B → T) := by
    ext x
    constructor
    · rintro (⟨y, _, rfl⟩ | rfl)
      · exact ⟨y,rfl⟩
      · exact ⟨b,rfl⟩
    · rintro ⟨y,rfl⟩
      by_cases h : y=b
      · exact Or.inr (congrArg Subtype.val h)
      · exact Or.inl ⟨y,h,rfl⟩
  have hfield : (K₀⟮v⟯).restrictScalars k = IntermediateField.adjoin k (Set.range (Subtype.val : B → T)) := by
    rw [← hunion]
    exact IntermediateField.adjoin_adjoin_left k S {v}
  have halg : Algebra.IsAlgebraic ((K₀⟮v⟯).restrictScalars k) T := hfield.symm ▸ hB.isAlgebraic_field
  let : Algebra.IsAlgebraic K₀⟮v⟯ T := halg
  apply dv_not_span_logarithmic (k := K₀) v h₀ s (fun i ↦ algebraMap k K₀ (c i)) u
  simpa only [map_sum, map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply,
    ← IsScalarTower.algebraMap_apply] using congrArg (KaehlerDifferential.map k K₀ T T) he

/-- The universal differential vanishes precisely on algebraic elements
in characteristic zero. -/
theorem differential_zero_iff_algebraic {T : Type*} [Field T] [Algebra k T] (v : T) :
    KaehlerDifferential.D k T v = 0 ↔ IsAlgebraic k v := by
  constructor
  · intro hv
    apply algebraic_of_exact_eq_log_sum v (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 1)
    simp [hv]
  · intro hv
    have hs : IsSeparable k v := PerfectField.separable_of_irreducible (minpoly.irreducible hv.isIntegral)
    have hroot := minpoly.aeval k v
    have h := (KaehlerDifferential.D k T).map_aeval (minpoly k v) v
    rw [hroot, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero hroot)

/-- If dv=du/u, both v and u are algebraic over the coefficient field. -/
theorem exact_dlog_algebraic {T : Type*} [Field T] [Algebra k T] (v u : T)
    (h : KaehlerDifferential.D k T v = u⁻¹ • KaehlerDifferential.D k T u) :
    IsAlgebraic k v ∧ IsAlgebraic k u := by
  have hv : IsAlgebraic k v := by
    apply algebraic_of_exact_eq_log_sum v (Finset.univ : Finset Unit) (fun _ ↦ 1) (fun _ ↦ u)
    simpa using h.symm
  refine ⟨hv, ?_⟩
  rw [(differential_zero_iff_algebraic v).mpr hv] at h
  rcases smul_eq_zero.mp h.symm with h₀ | hdu
  · rw [inv_eq_zero.mp h₀]
    exact isAlgebraic_zero
  · exact (differential_zero_iff_algebraic u).mp hdu

end Rational
end GaussianEndpoint.RationalLog
