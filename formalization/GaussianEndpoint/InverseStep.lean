import GaussianEndpoint.InvariantForms
import GaussianEndpoint.InversePrimitive
import GaussianEndpoint.SpectralCover
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Differential and field-theoretic obstructions to adjoining an inverse
primitive with derivative exp(-p). -/

namespace GaussianEndpoint.InverseStep

open Polynomial IntermediateField Submodule
open scoped Differential IntermediateField TensorProduct

noncomputable section

attribute [local instance 2000] HahnSeries.instAlgebra

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

/-- Pullback of differentials is injective through an arbitrary
characteristic-zero field extension, including transcendental covers. -/
theorem injective_pullback {S : Type*} [Field S] [Algebra k S] [Algebra S K]
    [IsScalarTower k S K] : Function.Injective (KaehlerDifferential.map k k S K) := by
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis S K
  let : Algebra.IsAlgebraic (adjoin S (Set.range ((↑) : s → K))) K := hs.isAlgebraic_field
  let : Algebra.FormallySmooth S K := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  have inj : Function.Injective (KaehlerDifferential.mapBaseChange k S K) :=
    (LinearMap.injective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k S K)).mpr
      (Subsingleton.elim _ _)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := K) S Ω[S⁄k] z).mp
  apply inj
  simpa only [KaehlerDifferential.mapBaseChange_tmul,one_smul,map_zero] using hz

/-- Independent spectral orders detect the two logarithmic forms even
when the ambient field has more than one transcendence parameter. -/
theorem spectral_log_independent (s₀ s₂ p₀ p₁ p₂ : k) (w U V : K)
    (hs₂ : s₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hw : Transcendental k w)
    (hu : U ≠ 0) (hv : V ≠ 0)
    (hs : (U+U⁻¹)+(V+V⁻¹) = algebraMap k K s₀ + algebraMap k K s₂*w^2)
    (hp : (U+U⁻¹)*(V+V⁻¹) = algebraMap k K p₀ + algebraMap k K p₁*w + algebraMap k K p₂*w^2) :
    LinearIndependent k ![logDifferential k U, logDifferential k V] := by
  let S := adjoin k ({w,U,V} : Set K)
  let t : S := ⟨w, subset_adjoin _ _ (by simp)⟩
  let u : S := ⟨U, subset_adjoin _ _ (by simp)⟩
  let v : S := ⟨V, subset_adjoin _ _ (by simp)⟩
  have gen : adjoin k {t,u,v} = ⊤ := by
    apply IntermediateField.map_injective S.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp [Set.image_insert_eq,S,t,u,v]
  obtain ⟨P,Q,det⟩ := exists_independent_spectral_expansions (E := AlgebraicClosure k)
    s₀ s₂ p₀ p₁ p₂ t u v hs₂ hp₁ hp₂
    ((transcendental_algebraMap_iff (algebraMap S K).injective).1 hw)
    (fun h ↦ hu (congrArg Subtype.val h)) (fun h ↦ hv (congrArg Subtype.val h))
    (Subtype.ext hs) (Subtype.ext hp) gen
  have nu : u ≠ 0 := fun h ↦ hu (congrArg Subtype.val h)
  have nv : v ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
  have hi : LinearIndependent k ![logDifferential k u, logDifferential k v] := by
    apply linearIndependent_of_two_tests (residueAtExpansion P) (residueAtExpansion Q)
    simp only [logDifferential, residueAtExpansion_log _ _ nu, residueAtExpansion_log _ _ nv]
    exact_mod_cast det
  rw [LinearIndependent.pair_iff] at hi ⊢
  intro a b h
  apply hi a b
  apply injective_pullback (K := K)
  simpa only [LinearMap.map_smul_of_tower, map_add,map_zero,pullback_logDifferential,
    IntermediateField.algebraMap_apply,u,v] using h

/-- An algebraic extension of a two-generator field has at most two
independent relative Kähler differentials. Thus two independent
horizontal spectral forms are a basis, and every horizontal
logarithmic difference has coefficients in k. -/
theorem horizontal_combination [Differential k] [Differential K] [DifferentialAlgebra k K]
    [Differential.ContainConstants k K]
    (T H L M U V f : K) (hgen : ∀ z : K, IsAlgebraic k⟮T,H⟯ z)
    (hi : LinearIndependent k ![logDifferential k U, logDifferential k V])
    (hL : L′ = U′/U) (hM : M′ = V′/V) (hf : f′ = H′/H) :
    ∃ a b : k, logDifference k f H = a • logDifference k L U + b • logDifference k M V := by
  classical
  let D := KaehlerDifferential.D k K
  have hspan : span K ({D T,D H} : Set Ω[K⁄k]) = ⊤ := by
    apply top_unique
    rw [← KaehlerDifferential.span_range_derivation,span_le]
    rintro _ ⟨x,rfl⟩
    change D x ∈ span K {D T,D H}
    simpa only [Set.image_insert_eq, Set.image_singleton,D] using
      InvariantForms.differential_mem_span x {T,H} (hgen x)
  let : FiniteDimensional K Ω[K⁄k] := .of_fg_top (hspan ▸ Submodule.fg_span ((Set.finite_singleton _).insert _))
  have upper : Module.finrank K Ω[K⁄k] ≤ 2 := by
    rw [← finrank_top K, ← hspan]
    apply le_trans (finrank_span_le_ncard (R := K) _ ((Set.finite_singleton _).insert _))
    by_cases h : D T = D H
    · simp [h]
    · simp [Set.ncard_pair h]
  let v := ![logDifference k L U,logDifference k M V]
  have hor (i : Fin 2) : IsHorizontal (v i) := by
    fin_cases i <;> first | exact isHorizontal_logDifference L U hL | exact isHorizontal_logDifference M V hM
  have ind : LinearIndependent K v := linearIndependent_horizontal_pair (hor 0) (hor 1)
    (independent_logDifferences L U M V hi)
  have dim : Fintype.card (Fin 2) = Module.finrank K Ω[K⁄k] :=
    le_antisymm ind.fintype_card_le_finrank (by simpa using upper)
  let B := basisOfLinearIndependentOfCardEqFinrank ind dim
  have bval : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank ind dim
  let z := logDifference k f H
  have hc := InvariantForms.horizontal_coefficients B (fun i ↦ bval ▸ hor i) z
    (isHorizontal_logDifference f H hf)
  obtain ⟨a,ha⟩ := hc 0
  obtain ⟨b,hb⟩ := hc 1
  refine ⟨a,b,?_⟩
  have hs := B.sum_repr z
  rw [Fin.sum_univ_two] at hs
  change B.coord 0 z • B 0 + B.coord 1 z • B 1 = z at hs
  rw [← ha,← hb,algebraMap_smul,algebraMap_smul] at hs
  simpa [bval,v,z] using hs.symm

/-- Subtracting the exact parts of the horizontal relation puts their
difference in the relative algebraic closure of k. Projecting the
remaining logarithmic relation to k(w) proves H algebraic over k(w)
as soon as both spectral arguments are. -/
theorem parts_of_combination (w f H L M U V : K) (a b : k) (hH : H ≠ 0)
    (hU : IsAlgebraic k⟮w⟯ U) (hV : IsAlgebraic k⟮w⟯ V)
    (h : logDifference k f H = a • logDifference k L U + b • logDifference k M V) :
    IsAlgebraic k (f-a • L-b • M) ∧ IsAlgebraic k⟮w⟯ H := by
  let D := KaehlerDifferential.D k K
  let z := f-a • L-b • M
  have hid : D z = logDifferential k H - a • logDifferential k U - b • logDifferential k V := by
    simp only [logDifference,smul_sub] at h
    simp only [z,D,map_sub,Derivation.map_smul]
    linear_combination (norm := abel) h
  have ha : IsAlgebraic k z := by
    apply RationalLog.algebraic_of_exact_eq_log_sum z (Finset.univ : Finset (Fin 3))
      ![1,-a,-b] ![H,U,V]
    rw [hid,Fin.sum_univ_three]
    simp [logDifferential, div_eq_mul_inv,mul_smul,algebraMap_smul]
    abel
  refine ⟨ha,?_⟩
  have hz := (RationalLog.differential_zero_iff_algebraic z).mpr ha
  rw [show D z = 0 from hz] at hid
  let φ := KaehlerDifferential.map k k⟮w⟯ K K
  have help (x : K) : φ (logDifferential k x) = logDifferential k⟮w⟯ x := by
    simp [φ,logDifferential,KaehlerDifferential.map_D]
  have proj := congrArg φ hid
  simp only [map_zero,map_sub,LinearMap.map_smul_of_tower, help] at proj
  simp only [logDifferential, (RationalLog.differential_zero_iff_algebraic U).mpr hU,
    (RationalLog.differential_zero_iff_algebraic V).mpr hV,smul_zero,sub_zero] at proj
  apply (RationalLog.differential_zero_iff_algebraic H).mp
  exact (smul_eq_zero.mp proj.symm).resolve_left (inv_ne_zero hH)

/-- The polynomial-field obstruction transports to any transcendental
element in any field extension. -/
theorem derivative_not_mem (p : k[X]) (hp : 2 ≤ p.natDegree) (T : K) (ht : Transcendental k T) :
    aeval T p.derivative ∉ k⟮aeval T p⟯ := by
  let e := RatFunc.algEquivOfTranscendental T ht
  let j : RatFunc k →ₐ[k] K := k⟮T⟯.val.comp e.toAlgHom
  have hj (q : k[X]) : j (algebraMap k[X] (RatFunc k) q) = aeval T q := by
    simp only [j, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, RatFunc.algEquivOfTranscendental_algebraMap]
    exact (Polynomial.aeval_algHom_apply _ _ _).symm
  intro h
  rw [← hj p.derivative, ← hj p, ← Set.image_singleton, ← IntermediateField.adjoin_map] at h
  obtain ⟨x,hx,he⟩ := h
  exact derivative_not_mem_polynomial_field p hp (j.injective he ▸ hx)

/-- If the coefficients of the minimal polynomial, their derivatives,
and the algebraic element lie in B, its derivative lies in B as well. -/
theorem deriv_mem_of_algebraic [Differential K] (A B : IntermediateField k K)
    (hAB : A ≤ B) (hD : ∀ x ∈ A, x′ ∈ B) (z : K) (hz : IsAlgebraic A z) (hb : z ∈ B) :
    z′ ∈ B := by
  have ev (q : A[X]) : aeval z q ∈ B := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simpa using B.add_mem hf hg
    | monomial n a => simpa [aeval_monomial] using B.mul_mem (hAB a.property) (B.pow_mem hb n)
  have dc (q : A[X]) : (aeval z q)′ - aeval z q.derivative * z′ ∈ B := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg =>
      convert B.add_mem hf hg using 1
      simp only [map_add,add_mul]; ring
    | monomial n a =>
      have ha := B.mul_mem (hD a a.property) (B.pow_mem hb n)
      convert ha using 1
      simp only [aeval_monomial, derivative_monomial, map_mul, map_natCast,
        Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, IntermediateField.algebraMap_apply]
      simp only [zpow_natCast]
      ring
  let p := minpoly A z
  have root : aeval z p = 0 := minpoly.aeval _ _
  have sep : IsSeparable A z := PerfectField.separable_of_irreducible (minpoly.irreducible hz.isIntegral)
  have hn := sep.aeval_derivative_ne_zero root
  have h := dc p
  rw [root, map_zero, zero_sub, neg_mem_iff] at h
  have hquot := B.div_mem h (ev p.derivative)
  rwa [mul_div_cancel_left₀ _ hn] at hquot

/-- If Dw is available in B, the previous lemma applies to any element
algebraic over k(w) which belongs to B. -/
theorem deriv_mem_over_parameter [Differential k] [Differential K] [DifferentialAlgebra k K]
    (w z : K) (B : IntermediateField k K) (hw : w ∈ B) (hdw : w′ ∈ B)
    (hz : IsAlgebraic k⟮w⟯ z) (hb : z ∈ B) : z′ ∈ B := by
  have inc : k⟮w⟯ ≤ B := adjoin_simple_le_iff.mpr hw
  apply deriv_mem_of_algebraic _ B inc _ z hz hb
  intro a ha
  induction ha using adjoin_induction with
  | mem x hx => exact (Set.mem_singleton_iff.mp hx) ▸ hdw
  | algebraMap x => rw [deriv_algebraMap]; exact B.algebraMap_mem _
  | add x y _ _ hx hy => simpa using B.add_mem hx hy
  | mul x y xm ym hx hy =>
    simpa [Derivation.leibniz,smul_eq_mul] using B.add_mem (B.mul_mem (inc xm) hy) (B.mul_mem (inc ym) hx)
  | inv x xm hx =>
    simpa [Derivation.leibniz_inv,smul_eq_mul] using B.mul_mem (B.neg_mem (B.inv_mem (B.pow_mem (inc xm) 2))) hx

/-- A first occurrence of the fiber parameter on an inverse-primitive
stage is impossible, provided its total derivative lies in the field
prescribed by the gauge-slope equation. The spectral field may have
arbitrary algebraic extensions inside K. -/
theorem no_inverse_stage [Differential k] [Differential K] [DifferentialAlgebra k K]
    [Differential.ContainConstants k K]
    (s₀ s₂ p₀ p₁ p₂ : k) (w U V R L M T H : K) (p : k[X]) (b₀ : k)
    (hs₂ : s₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hw : Transcendental k w)
    (hu : U ≠ 0) (hv : V ≠ 0)
    (hs : (U+U⁻¹)+(V+V⁻¹) = algebraMap k K s₀ + algebraMap k K s₂*w^2)
    (hprod : (U+U⁻¹)*(V+V⁻¹) = algebraMap k K p₀ + algebraMap k K p₁*w + algebraMap k K p₂*w^2)
    (hU : IsAlgebraic k⟮w⟯ U) (hV : IsAlgebraic k⟮w⟯ V) (hR : IsAlgebraic k⟮w⟯ R)
    (stationary : L = R*M) (hL : L′ = U′/U) (hM : M′ = V′/V)
    (hgen : ∀ z : K, IsAlgebraic k⟮T,H⟯ z)
    (hdegree : 2 ≤ p.natDegree) (hconst : Differential.mapCoeffs p = 0)
    (hH : H ≠ 0) (hb₀ : b₀ ≠ 0) (hT' : T′ = algebraMap k K b₀ * H)
    (hH' : H′ = algebraMap k K b₀ * H^2 * aeval T p.derivative)
    (slope : w′ ∈ (algebraicClosure k⟮w⟯ K)⟮M⟯) : False := by
  classical
  let A := algebraicClosure k⟮w⟯ K
  let A₀ := A.restrictScalars k
  let f := aeval T p
  have hf : f′ = H′ / H := by
    rw [Differential.deriv_aeval_eq,hconst,map_zero,zero_add,hT',hH']
    field_simp
  have hi := spectral_log_independent s₀ s₂ p₀ p₁ p₂ w U V hs₂ hp₁ hp₂ hw hu hv hs hprod
  obtain ⟨a,b,rel⟩ := horizontal_combination T H L M U V f hgen hi hL hM hf
  obtain ⟨az,ah⟩ := parts_of_combination w f H L M U V a b hH hU hV rel
  let z := f-a • L-b • M
  let c := algebraMap k K a * R + algebraMap k K b
  have hcz : f = z + c*M := by simp only [c,z,Algebra.smul_def,stationary]; ring
  have zm : z ∈ A := mem_algebraicClosure_iff.mpr (az.extendScalars (algebraMap k k⟮w⟯).injective)
  have cm : c ∈ A := A₀.add_mem (A₀.mul_mem (A₀.algebraMap_mem a) (mem_algebraicClosure_iff.mpr hR))
    (A₀.algebraMap_mem b)
  have hm : H ∈ A := mem_algebraicClosure_iff.mpr ah
  have wt : Transcendental A T := by
    intro at'
    have tm : T ∈ A := mem_algebraicClosure_iff.mpr ((isIntegral_trans (R := k⟮w⟯) T at'.isIntegral).isAlgebraic)
    have incl : k⟮T,H⟯ ≤ A₀ := adjoin_le_iff.mpr (by rintro _ (rfl|rfl); exacts [tm,hm])
    let := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let : IsScalarTower k⟮T,H⟯ A₀ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have alg (x : K) : IsAlgebraic k⟮w⟯ x := by
      have ax := (hgen x).extendScalars (algebraMap k⟮T,H⟯ A₀).injective
      exact (isIntegral_trans (R := k⟮w⟯) x (show IsIntegral A x from ax.isIntegral)).isAlgebraic
    have hsep (x : K) : IsSeparable k⟮w⟯ x :=
      PerfectField.separable_of_irreducible (minpoly.irreducible (alg x).isIntegral)
    let : FiniteDimensional K Ω[K⁄k] := .of_fg_top (span_parameter_differential w hsep ▸ Submodule.fg_span_singleton _)
    have hiK := linearIndependent_horizontal_pair (isHorizontal_logDifference (k := k) L U hL)
      (isHorizontal_logDifference (k := k) M V hM) (independent_logDifferences L U M V hi)
    have lower : 2 ≤ Module.finrank K Ω[K⁄k] := by simpa using hiK.fintype_card_le_finrank
    have upper := finrank_differentials_le_one w hsep
    omega
  let q := p.map (algebraMap k A₀)
  have qdeg : q.natDegree = p.natDegree := Polynomial.natDegree_map _
  have fq : aeval T q = f := aeval_map_algebraMap A₀ T p
  have htf : Transcendental A₀ f := by
    rw [← fq]
    exact (show Transcendental A₀ T from wt).aeval q (by omega)
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by
        rw [h,Polynomial.natDegree_zero] at qdeg; omega)))
  have cn : c ≠ 0 := by
    intro hc
    have eq : f = z := by simpa [hc] using hcz
    exact htf (eq ▸ isAlgebraic_algebraMap (R := A₀) (A := K) (⟨z,zm⟩ : A₀))
  let B := A⟮f⟯
  let B₀ := ((B.restrictScalars k⟮w⟯).restrictScalars k)
  have inc (x : K) (hx : x ∈ A) : x ∈ B := B.algebraMap_mem (⟨x,hx⟩ : A)
  have mm : M ∈ B := by
    have eq : M = (f-z)/c := by apply (eq_div_iff cn).2; rw [hcz]; ring
    rw [eq]
    exact B.div_mem (B.sub_mem (mem_adjoin_simple_self _ _) (inc _ zm)) (inc _ cm)
  have wm : w ∈ B := inc _ (A.algebraMap_mem (AdjoinSimple.gen k w))
  have dw : w′ ∈ B := (adjoin_simple_le_iff.mpr mm : A⟮M⟯ ≤ B) slope
  have dh : H′ ∈ B := deriv_mem_over_parameter w H B₀ wm dw ah (inc _ hm)
  have pd : aeval T p.derivative ∈ B := by
    have eq : aeval T p.derivative = H′ / (algebraMap k K b₀ * H^2) := by
      rw [hH']; field_simp [(_root_.map_ne_zero _).mpr hb₀]
    rw [eq]
    exact B.div_mem dh (B.mul_mem (show algebraMap k K b₀ ∈ B from B₀.algebraMap_mem b₀) (pow_mem (inc _ hm) 2))
  apply derivative_not_mem q (by omega) T (show Transcendental A₀ T from wt)
  rw [fq, show q.derivative = p.derivative.map (algebraMap k A₀) from Polynomial.derivative_map ..,
    aeval_map_algebraMap]
  exact pd

end

end GaussianEndpoint.InverseStep
