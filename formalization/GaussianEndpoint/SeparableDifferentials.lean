import GaussianEndpoint.Residues
import GaussianEndpoint.AlgebraicDerivation

/-! Pullback of relative forms and logarithmic residue tests through an algebraic
field extension in characteristic zero. -/

namespace GaussianEndpoint

noncomputable section

open scoped Differential

variable {k S K : Type*} [Field k] [Field S] [Field K] [Algebra k S] [Algebra k K]
  [Algebra S K] [IsScalarTower k S K] [CharZero S] [Algebra.IsAlgebraic S K]

/-- Every relative tangent derivation on the smaller field extends to the
larger field. The total differential structure used to construct the extension
is local to the proof. -/
theorem extend_relative_derivation (δ : Derivation k S S) :
    ∃ D : Derivation k K K, ∀ a : S, D (algebraMap S K a) = algebraMap S K (δ a) := by
  let : Differential S := ⟨δ.restrictScalars ℤ⟩
  let := AlgebraicDerivation.extended S (L := K)
  let : DifferentialAlgebra S K := AlgebraicDerivation.extended_algebra _
  have hc (a : k) : (algebraMap k K a)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply k S K, deriv_algebraMap]
    change algebraMap S K (δ (algebraMap k S a)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  let D : Derivation k K K := {
    toFun := Differential.deriv
    map_add' := map_add _
    map_smul' := by
      intro a x
      rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero]
      simp [Algebra.smul_def]
    map_one_eq_zero' := Differential.deriv.map_one_eq_zero
    leibniz' := Differential.deriv.leibniz }
  exact ⟨D, fun a => deriv_algebraMap a⟩

/-- Pullback into an algebraic characteristic-zero field extension is injective
on relative Kähler differentials. A tangent functional that detects a form
extends and still detects its pullback. -/
theorem injective_differential_pullback :
    Function.Injective (KaehlerDifferential.map k k S K) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  by_contra nx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one S nx
  let δ := f.compDer (KaehlerDifferential.D k S)
  obtain ⟨D, hD⟩ := extend_relative_derivation (K := K) δ
  let pull := KaehlerDifferential.map k k S K
  let lift := D.liftKaehlerDifferential.restrictScalars S
  have h : lift.comp pull = (Algebra.linearMap S K).comp f := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change D.liftKaehlerDifferential (pull (KaehlerDifferential.D k S a)) = algebraMap S K (δ a)
    rw [show pull = _ from rfl, KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, hD]
  have contradiction := DFunLike.congr_fun h x
  change lift (KaehlerDifferential.map k k S K x) = algebraMap S K (f x) at contradiction
  simp [hx, hf] at contradiction

omit [CharZero S] [Algebra.IsAlgebraic S K] in
/-- Pullback carries the logarithmic differential to the logarithmic
differential of the image. -/
theorem pullback_logDifferential (u : S) :
    KaehlerDifferential.map k k S K (logDifferential k u) =
      logDifferential k (algebraMap S K u) := by
  rw [logDifferential, logDifferential, map_smul, KaehlerDifferential.map_D, ← map_inv₀, algebraMap_smul]

/-- Two independent order vectors on the smaller spectral field still rule
out a base-linear relation among the two logarithmic differentials on a
possibly infinite algebraic extension. Both Laurent expansions are taken on the smaller field. -/
theorem independent_logDifferentials_on_cover {E : Type*} [Field E] [CharZero E] [Algebra k E]
    (P Q : S →ₐ[k] HahnSeries ℤ E) (X Y : S) (hx : X ≠ 0) (hy : Y ≠ 0)
    (det : (P X).order * (Q Y).order ≠ (P Y).order * (Q X).order) :
    LinearIndependent k ![logDifferential k (algebraMap S K X), logDifferential k (algebraMap S K Y)] := by
  have h : LinearIndependent k ![logDifferential k X, logDifferential k Y] := by
    apply linearIndependent_of_two_tests (residueAtExpansion P) (residueAtExpansion Q)
    simp only [logDifferential, residueAtExpansion_log _ _ hx, residueAtExpansion_log _ _ hy]
    exact_mod_cast det
  let p := (KaehlerDifferential.map k k S K).restrictScalars k
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  apply h a b
  apply injective_differential_pullback (K := K)
  change p (a • logDifferential k X + b • logDifferential k Y) = p 0
  simpa only [map_add, map_zero, map_smul, p, LinearMap.restrictScalars_apply,
    pullback_logDifferential] using hab

end
end GaussianEndpoint
