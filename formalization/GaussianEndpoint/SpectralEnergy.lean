import GaussianEndpoint.Witness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.IntervalCases

/-! Spectral identification of the witness energy. The characteristic polynomial of the
positive lift is determined by its trace and second principal-minor sum because it is
conjugate to its inverse. These are compared with a diagonal matrix of reciprocal pairs. -/
namespace GaussianEndpoint.SpectralEnergy

open Matrix Polynomial
noncomputable section

private abbrev M := Matrix (Fin 5) (Fin 5) ℝ

private theorem exchange_square : exchange * exchange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [exchange, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.one_apply]

/-- The characteristic polynomial is anti-reciprocal for a positive matrix in the lift. -/
private theorem charpoly_reciprocal {G : M} (hpos : G.PosDef) (hG : G * exchange * G = exchange) :
    G.charpoly = -G.charpoly.reverse := by
  have hi : G⁻¹ = exchange * G * exchange :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, exchange_square])
  have hunit := hpos.isUnit
  have hJ := congrArg Matrix.det exchange_square
  have hdet := congrArg Matrix.det hG
  simp only [Matrix.det_mul, Matrix.det_one] at hJ hdet
  have hJnz : exchange.det ≠ 0 := by intro h; simp [h] at hJ
  have hs : G.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hJnz
    linear_combination hdet
  have hone : G.det = 1 := (sq_eq_sq₀ hpos.det_pos.le zero_le_one).mp (by simpa using hs)
  have hconj : G⁻¹.charpoly = G.charpoly := by
    rw [hi, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, exchange_square, one_mul]
  have h := Matrix.charpoly_inv G hunit
  rw [hconj, hone, ← Matrix.reverse_charpoly] at h
  norm_num at h
  exact h

private theorem principal_trace_square (G : M) :
    2 * principalPairs G = G.trace ^ 2 - (G ^ 2).trace := by
  simp [principalPairs, Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

private theorem trace_sq_spectral {G : M} (hG : G.IsHermitian) :
    (G ^ 2).trace = ∑ i, hG.eigenvalues i ^ 2 := by
  conv_lhs => rw [hG.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.diagonal_pow]

private theorem coeff3_diagonal (v : Fin 5 → ℝ) :
    2 * (∏ i, (X - C (v i))).coeff 3 = (∑ i, v i) ^ 2 - ∑ i, (v i) ^ 2 := by
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_empty, mul_one, add_zero]
  norm_num [sub_mul, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_mul_X, Polynomial.coeff_X,
    Polynomial.coeff_C, ← mul_assoc, Polynomial.coeff_mul_X_sub_C]
  ring

private theorem coeff3_principal {G : M} (hG : G.IsHermitian) : G.charpoly.coeff 3 = principalPairs G := by
  have h := coeff3_diagonal hG.eigenvalues
  have hc := hG.charpoly_eq
  have ht := hG.trace_eq_sum_eigenvalues
  rw [hc]
  simp only [RCLike.ofReal_real_eq_id, id_eq] at ht ⊢
  rw [← ht, ← trace_sq_spectral hG] at h
  linarith [principal_trace_square G]

private theorem charpoly_eq_of_invariants {G H : M} (hg : G.PosDef) (hh : H.PosDef)
    (hG : G * exchange * G = exchange) (hH : H * exchange * H = exchange)
    (ht : G.trace = H.trace) (hp : principalPairs G = principalPairs H) :
    G.charpoly = H.charpoly := by
  have hd (A : M) : A.charpoly.natDegree = 5 := by simp
  have h5 (A : M) : A.charpoly.coeff 5 = 1 := by simpa only [hd] using A.charpoly_monic.coeff_natDegree
  have h4 : G.charpoly.coeff 4 = H.charpoly.coeff 4 := by
    have h₁ := G.trace_eq_neg_charpoly_coeff
    have h₂ := H.trace_eq_neg_charpoly_coeff
    simp only [Fintype.card_fin] at h₁ h₂
    linarith
  have h3 : G.charpoly.coeff 3 = H.charpoly.coeff 3 := by
    rw [coeff3_principal hg.isHermitian, coeff3_principal hh.isHermitian, hp]
  have href {A : M} (hA : A.charpoly = -A.charpoly.reverse) (i : ℕ) (hi : i ≤ 5) :
      A.charpoly.coeff i = -A.charpoly.coeff (5 - i) := by
    have h := congrArg (fun q : ℝ[X] => q.coeff i) hA
    simpa only [coeff_neg, coeff_reverse, hd, revAt_le hi] using h
  have rg := href (A := G) (charpoly_reciprocal hg hG)
  have rh := href (A := H) (charpoly_reciprocal hh hH)
  apply (ext_iff_natDegree_le (hd G).le (hd H).le).mpr
  intro i hi
  interval_cases i
  · rw [rg 0 (by decide), rh 0 (by decide)]
    norm_num [h5]
  · rw [rg 1 (by decide), rh 1 (by decide)]
    norm_num [h4]
  · rw [rg 2 (by decide), rh 2 (by decide)]
    norm_num [h3]
  · exact h3
  · exact h4
  · exact (h5 G).trans (h5 H).symm

def modelValues (U V : ℝ) : Fin 5 → ℝ := ![U * V, U / V, 1, (U * V)⁻¹, V / U]
private def model (U V : ℝ) : M := Matrix.diagonal (modelValues U V)

private theorem model_pos {U V : ℝ} (hu : 0 < U) (hv : 0 < V) : (model U V).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> dsimp [modelValues] <;> positivity

private theorem model_exchange {U V : ℝ} (hu : 0 < U) (hv : 0 < V) :
    model U V * exchange * model U V = exchange := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [model, modelValues, exchange, Matrix.mul_apply, Matrix.diagonal_apply,
      hu.ne', hv.ne'] <;> field_simp

private theorem model_invariants {U V : ℝ} (hu : 0 < U) (hv : 0 < V) :
    (model U V).trace - 1 = (U + U⁻¹) * (V + V⁻¹) ∧
      principalPairs (model U V) + (model U V).trace + 1 = ((U + U⁻¹) + (V + V⁻¹)) ^ 2 := by
  constructor <;> simp [model, modelValues, principalPairs, Matrix.trace, Matrix.diag,
    Matrix.diagonal_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

theorem spectralArgument_reciprocal {r : ℝ} (hr : 2 < r) :
    0 < Stationarity.spectralArgument r ∧
      Stationarity.spectralArgument r + (Stationarity.spectralArgument r)⁻¹ = r := by
  have hrad : 0 ≤ r ^ 2 - 4 := by nlinarith
  have hs := Real.sq_sqrt hrad
  have hpos : 0 < Stationarity.spectralArgument r := by unfold Stationarity.spectralArgument; positivity
  refine ⟨hpos, ?_⟩
  field_simp
  unfold Stationarity.spectralArgument
  nlinarith

theorem witness_roots {t e w : ℝ}
    (hxy : Stationarity.lowRoot t e w < Stationarity.highRoot t e w) :
    Stationarity.highRoot t e w + Stationarity.lowRoot t e w = Stationarity.spectralSum t e w ∧
    Stationarity.highRoot t e w * Stationarity.lowRoot t e w = Stationarity.spectralProduct t e w := by
  unfold Stationarity.highRoot Stationarity.lowRoot at *
  have hpos : 0 < Real.sqrt ((Stationarity.spectralSum t e w) ^ 2 - 4 * Stationarity.spectralProduct t e w) := by
    linarith
  constructor
  · ring
  · nlinarith [Real.sq_sqrt (Real.sqrt_pos.mp hpos).le]

/-- Characteristic polynomial of the normalized lift, with independently
varying positive variances and mean coordinates. -/
theorem lift_charpoly_of_roots {a b u v w x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : 2 < y) (hxy : y < x) (hrS : x+y = spectralSum a b u v w)
    (hrP : x*y = spectralProduct a b u v w) :
    (diagonalLift a b u v w).charpoly =
      ∏ i, (X - C (modelValues (Stationarity.spectralArgument x) (Stationarity.spectralArgument y) i)) := by
  have hG := diagonalLift_posDef a b u v w ha hb
  have hJ := diagonalLift_preserves_exchange a b u v w ha.ne' hb.ne'
  have hp := trace_sub_one_eq_product a b u v w
  have hs := spectralSum_sq a b u v w ha hb
  obtain ⟨hu, hU⟩ := spectralArgument_reciprocal (hy.trans hxy)
  obtain ⟨hv, hV⟩ := spectralArgument_reciprocal hy
  obtain ⟨hmP, hmS⟩ := model_invariants hu hv
  rw [hU, hV, hrP] at hmP
  rw [hU, hV, hrS] at hmS
  have htrace := sub_left_inj.mp (hp.trans hmP.symm)
  apply Eq.trans (b := (model _ _).charpoly) _ (Matrix.charpoly_diagonal _)
  apply charpoly_eq_of_invariants hG (model_pos hu hv) hJ (model_exchange hu hv) htrace
  linarith only [hs, hmS, htrace]

/-- The eigenvalue multiset of the five-dimensional lift on the witness. -/
theorem witness_charpoly {t e w : ℝ} (ht : 0 < t) (hy : 2 < Stationarity.lowRoot t e w)
    (hxy : Stationarity.lowRoot t e w < Stationarity.highRoot t e w) :
    let U := Stationarity.spectralArgument (Stationarity.highRoot t e w)
    let V := Stationarity.spectralArgument (Stationarity.lowRoot t e w)
    (diagonalLift t 2 e e w).charpoly = ∏ i, (X - C (modelValues U V i)) := by
  obtain ⟨hs,hp⟩ := witness_roots hxy
  exact lift_charpoly_of_roots ht (by norm_num) hy hxy
    (hs.trans (witness_sum ..).symm) (hp.trans (witness_product ..).symm)

/-- The energy is half the trace of the square of the real matrix logarithm, defined by
the continuous functional calculus for self-adjoint matrices. -/
def logEnergy (G : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := ((cfc Real.log G) ^ 2).trace / 2

private theorem logEnergy_eq_root_sum {G : M} (hG : G.IsHermitian) :
    logEnergy G = ((G.charpoly.roots.map (fun r => Real.log r ^ 2)).sum) / 2 := by
  unfold logEnergy
  rw [hG.cfc_eq, Matrix.IsHermitian.cfc, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, hG.roots_charpoly_eq_eigenvalues]
  simp [Matrix.diagonal_pow, Function.comp_def, Finset.sum]

/-- The matrix logarithm energy equals the energy of the two spectral roots. -/
theorem lift_energy_of_roots {a b u v w x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : 2 < y) (hxy : y < x) (hs : x+y = spectralSum a b u v w)
    (hp : x*y = spectralProduct a b u v w) :
    logEnergy (diagonalLift a b u v w) = 2*(Stationarity.spectralLog x^2+Stationarity.spectralLog y^2) := by
  let U := Stationarity.spectralArgument x
  let V := Stationarity.spectralArgument y
  have hu : 0 < U := (spectralArgument_reciprocal (hy.trans hxy)).1
  have hv : 0 < V := (spectralArgument_reciprocal hy).1
  have hpoly := lift_charpoly_of_roots ha hb hy hxy hs hp
  have hroots : (diagonalLift a b u v w).charpoly.roots =
      Finset.univ.val.map (modelValues U V) := by
    rw [hpoly, Polynomial.roots_prod]
    · simp [U, V]
    · simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero]
  rw [logEnergy_eq_root_sum (diagonalLift_posDef _ _ _ _ _ ha hb).isHermitian, hroots]
  change ((Finset.univ.val.map (modelValues U V)).map (fun r => Real.log r ^ 2)).sum / 2 =
    2 * (Real.log U ^ 2 + Real.log V ^ 2)
  rw [Multiset.map_map]
  change (∑ i : Fin 5, Real.log (modelValues U V i) ^ 2) / 2 = _
  simp [modelValues, Fin.sum_univ_succ, Real.log_mul hu.ne' hv.ne', Real.log_div hu.ne' hv.ne',
    Real.log_div hv.ne' hu.ne', Real.log_mul (inv_ne_zero hv.ne') (inv_ne_zero hu.ne')]
  ring

theorem witness_energy {t e w : ℝ} (ht : 0 < t) (hy : 2 < Stationarity.lowRoot t e w)
    (hxy : Stationarity.lowRoot t e w < Stationarity.highRoot t e w) :
    logEnergy (diagonalLift t 2 e e w) = Stationarity.energy t e w := by
  obtain ⟨hs,hp⟩ := witness_roots hxy
  exact lift_energy_of_roots ht (by norm_num) hy hxy
    (hs.trans (witness_sum ..).symm) (hp.trans (witness_product ..).symm)

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm formulation of the same matrix logarithm energy. -/
theorem logEnergy_eq_frobenius (G : Matrix (Fin 5) (Fin 5) ℝ) :
    logEnergy G = ‖cfc Real.log G‖ ^ 2 / 2 := by
  let L := cfc Real.log G
  have hL : L.IsHermitian := IsSelfAdjoint.cfc
  have hs (i j : Fin 5) : L j i = L i j := by simpa using hL.apply i j
  have hnorm : ‖L‖ ^ 2 = ∑ i, ∑ j, (L i j) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs]
  change (L ^ 2).trace / 2 = ‖L‖ ^ 2 / 2
  rw [hnorm]
  congr 1
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]

open Filter in
open scoped Topology in
/-- Near the base endpoint this energy equality holds simultaneously for the full fiber. -/
theorem eventually_witness_energy :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), ∀ w,
      logEnergy (diagonalLift p.1 2 p.2 p.2 w) = Stationarity.energy p.1 p.2 w := by
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [ht, Stationarity.eventually_regular] with p ht hr w
  obtain ⟨hy, hy3, hx3⟩ := hr w
  exact witness_energy ht hy (hy3.trans hx3)

open Filter in
open scoped Topology Matrix.Norms.Frobenius in
/-- On an entire parameter neighborhood, the minimizing branch from the scalar analysis
uniquely minimizes the actual Frobenius norm squared of the matrix logarithm. -/
theorem analytic_matrix_minimizer :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8, 0) ∧ g (8, 0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 →
        let F := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖ ^ 2 / 2
        (∀ w, F (g p) ≤ F w) ∧ (∀ w, F w = F (g p) ↔ w = g p) ∧
          0 < deriv (deriv F) (g p) := by
  obtain ⟨g, ha, hg0, hm⟩ := Stationarity.analytic_minimizer
  refine ⟨g, ha, hg0, ?_⟩
  filter_upwards [hm, eventually_witness_energy] with p hm henergy he
  let F (w : ℝ) := ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖ ^ 2 / 2
  have hF : F = Stationarity.energy p.1 p.2 := funext fun w => (logEnergy_eq_frobenius _).symm.trans (henergy w)
  change (∀ w, F (g p) ≤ F w) ∧ (∀ w, F w = F (g p) ↔ w = g p) ∧ 0 < deriv (deriv F) (g p)
  rw [hF]
  exact (hm he).2

end
end GaussianEndpoint.SpectralEnergy
