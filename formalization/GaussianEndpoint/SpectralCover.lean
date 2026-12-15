import GaussianEndpoint.NormLog
import GaussianEndpoint.RankOne
import GaussianEndpoint.SeparableDifferentials
import GaussianEndpoint.SpectralExpansions

/-! The rank-one differential obstruction on a cover of the spectral field. -/

namespace GaussianEndpoint

open scoped Differential IntermediateField
open HahnSeries

noncomputable section

variable {k S K : Type*} [Field k] [Field S] [Field K] [CharZero k]
    [Algebra k S] [Algebra S K] [Algebra k K] [IsScalarTower k S K]

attribute [local instance 2000] HahnSeries.instAlgebra

theorem independent_logDifferences
    (lX X lY Y : K) (hi : LinearIndependent k ![logDifferential k X, logDifferential k Y]) :
    LinearIndependent k ![logDifference k lX X, logDifference k lY Y] := by
  apply LinearIndependent.pair_iff.2
  intro a b hab
  let v := a • lX + b • lY
  let d := KaehlerDifferential.D k K
  have hd : d v = a • logDifferential k X + b • logDifferential k Y := by
    dsimp only [logDifference] at hab
    simp only [smul_sub] at hab
    simp only [d, v, map_add, Derivation.map_smul]
    linear_combination (norm := abel) hab
  have scale (c : k) (u : K) :
      (algebraMap k K c / u) • d u = c • logDifferential k u := by
    rw [div_eq_mul_inv, mul_smul, algebraMap_smul]
    rfl
  have hv : IsAlgebraic k v := by
    apply RationalLog.algebraic_of_exact_eq_log_sum v (Finset.univ : Finset (Fin 2)) ![a,b] ![X,Y]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (algebraMap k K a / X) • d X + (algebraMap k K b / Y) • d Y = d v
    rw [scale, scale]
    exact hd.symm
  have hsep : IsSeparable k v := PerfectField.separable_of_irreducible (minpoly.irreducible hv.isIntegral)
  have hroot := minpoly.aeval k v
  have hdiff := d.map_aeval (minpoly k v) v
  rw [hroot, map_zero] at hdiff
  have hzero : d v = 0 := (smul_eq_zero.mp hdiff.symm).resolve_left (hsep.aeval_derivative_ne_zero hroot)
  exact LinearIndependent.pair_iff.mp hi a b (hd.symm.trans hzero)

/-- No algebraic extension of the generated spectral field of transcendence degree at
most one can contain both logarithmic primitives with the stated differential
constants. The Laurent places are constructed from the spectral equations. -/
theorem no_two_logs_on_spectral_cover [Algebra.IsAlgebraic S K]
    [Differential k] [Differential K] [DifferentialAlgebra k K] [Differential.ContainConstants k K]
    (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : S) (hs₂ : s₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hw : Transcendental k w) (nX : X ≠ 0) (nY : Y ≠ 0)
    (hs : (X + X⁻¹) + (Y + Y⁻¹) = algebraMap k S s₀ + algebraMap k S s₂ * w^2)
    (hp : (X + X⁻¹) * (Y + Y⁻¹) =
      algebraMap k S p₀ + algebraMap k S p₁ * w + algebraMap k S p₂ * w^2)
    (gen : IntermediateField.adjoin k {w, X, Y} = ⊤) (degree : Algebra.trdeg k K ≤ 1) :
    ¬ ∃ lX lY : K, lX′ = (algebraMap S K X)′ / algebraMap S K X ∧
      lY′ = (algebraMap S K Y)′ / algebraMap S K Y := by
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨P, Q, det⟩ := exists_independent_spectral_expansions (E := AlgebraicClosure k)
    s₀ s₂ p₀ p₁ p₂ w X Y hs₂ hp₁ hp₂ hw nX nY hs hp gen
  have hi := independent_logDifferentials_on_cover (K := K) P Q X Y nX nY det
  rintro ⟨lX,lY,hX,hY⟩
  have independent := linearIndependent_horizontal_pair
    (isHorizontal_logDifference (k := k) _ _ hX) (isHorizontal_logDifference (k := k) _ _ hY)
    (independent_logDifferences lX _ lY _ hi)
  have hsep := separable_over_parameter (algebraMap S K w)
    ((transcendental_algebraMap_iff (algebraMap S K).injective).2 hw) degree
  let : FiniteDimensional K Ω[K⁄k] := .of_fg_top <| by
    rw [← span_parameter_differential _ hsep]
    exact Submodule.fg_span_singleton _
  have bound : 2 ≤ Module.finrank K Ω[K⁄k] := by simpa using independent.fintype_card_le_finrank
  have upper := finrank_differentials_le_one _ hsep
  omega

/-- An arbitrary rank-one differential field containing a transcendental
spectral parameter and its two reciprocal arguments cannot contain both
logarithmic primitives. The spectral subfield and its algebraic extension
inside the given field are constructed in the proof. -/
theorem no_two_spectral_logs_in_rank_one
    [Differential k] [Differential K] [DifferentialAlgebra k K] [Differential.ContainConstants k K]
    (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : K) (hs₂ : s₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hw : Transcendental k w) (nX : X ≠ 0) (nY : Y ≠ 0)
    (hs : (X+X⁻¹)+(Y+Y⁻¹) = algebraMap k K s₀ + algebraMap k K s₂*w^2)
    (hp : (X+X⁻¹)*(Y+Y⁻¹) =
      algebraMap k K p₀ + algebraMap k K p₁*w + algebraMap k K p₂*w^2)
    (degree : Algebra.trdeg k K ≤ 1) : ¬ ∃ lX lY : K, lX′ = X′/X ∧ lY′ = Y′/Y := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let L := IntermediateField.adjoin k ({w, X, Y} : Set K)
  let w₀ : L := ⟨w, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x₀ : L := ⟨X, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let y₀ : L := ⟨Y, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have gen : IntermediateField.adjoin k {w₀, x₀, y₀} = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp [Set.image_insert_eq, L, w₀, x₀, y₀]
  have incl : k⟮w⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr w₀.property
  let := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower k⟮w⟯ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic k⟮w⟯ K :=
    ⟨fun a => (separable_over_parameter w hw degree a).isIntegral.isAlgebraic⟩
  let : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.extendScalars (algebraMap k⟮w⟯ L).injective
  apply no_two_logs_on_spectral_cover (K := K) s₀ s₂ p₀ p₁ p₂ w₀ x₀ y₀ hs₂ hp₁ hp₂
    ((transcendental_algebraMap_iff (algebraMap L K).injective).1 hw)
    (fun h => nX (congrArg Subtype.val h)) (fun h => nY (congrArg Subtype.val h)) _ _ gen degree
  · exact Subtype.ext hs
  · exact Subtype.ext hp

end
end GaussianEndpoint
