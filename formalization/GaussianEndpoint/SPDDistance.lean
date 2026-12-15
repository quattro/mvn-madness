import GaussianEndpoint.Cholesky
import GaussianEndpoint.HorizontalPaths
import GaussianEndpoint.SpectralEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The affine-invariant SPD distance from the identity, in one quarter of the
trace metric. Logarithms of the Cholesky diagonal are a contraction when the endpoint
is diagonal; constant orthogonal conjugation handles a general endpoint. -/
namespace GaussianEndpoint.SPDDistance

open Matrix Filter MeasureTheory
open scoped Topology Interval
noncomputable section

abbrev M := Cholesky.Mat 5

def velocity (A : ℝ → M) (t : ℝ) : M := fun i j => deriv (fun t => A t i j) t

def speedSq (A : ℝ → M) (t : ℝ) : ℝ := (((A t)⁻¹ * velocity A t)^2).trace / 4

def length (A : ℝ → M) : ℝ := ∫ t in 0..1, Real.sqrt (speedSq A t)

def Smooth (A : ℝ → M) : Prop := ∀ i j, ContDiff ℝ 1 (fun t => A t i j)

private theorem velocity_mul {A B : ℝ → M} (ha : Smooth A) (hb : Smooth B) (t : ℝ) :
    velocity (fun t => A t * B t) t = velocity A t * B t + A t * velocity B t := by
  ext i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
     (((ha i k).differentiable (by simp) t).hasDerivAt.mul ((hb k j).differentiable (by simp) t).hasDerivAt))
  simpa only [velocity, Matrix.mul_apply, Matrix.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using h.deriv

private theorem mul_diag_of_lower {A B : M} (ha : A.IsLowerTriangular) (hb : B.IsLowerTriangular) (i : Fin 5) :
    (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ h
    rcases lt_or_gt_of_ne h with h|h
    · rw [hb h, mul_zero]
    · rw [ha h, zero_mul]
  · simp

private theorem sum_diag_le (A : M) :
    ∑ i, (A i i)^2 ≤ ∑ i, ∑ j, (A i j)^2 := by
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def cholBody (A : ℝ → M) (t : ℝ) : M :=
  (Cholesky.factor (A t))⁻¹ * velocity (fun s => Cholesky.factor (A s)) t

/-- The lower triangular Cholesky velocity and the full affine-invariant speed. -/
theorem chol_body_spec {A : ℝ → M} (ha : Smooth A) (hp : ∀ t, (A t).PosDef) (t : ℝ) :
    let W := cholBody A t
    W.IsLowerTriangular ∧
    velocity (fun s => Cholesky.factor (A s)) t = Cholesky.factor (A t)*W ∧
    (∀ i, W i i = deriv (fun s => Real.log (Cholesky.factor (A s) i i)) t) ∧
    4 * speedSq A t = ∑ i, ∑ j, (W i j + W j i)^2 := by
  let L (s : ℝ) := Cholesky.factor (A s)
  let I := (L t)⁻¹
  let W := I * velocity L t
  have hl : Smooth L := Cholesky.factor_smooth ha hp
  have hspec (s : ℝ) := Cholesky.factor_spec (A s) (hp s)
  have htri : (L t).IsLowerTriangular := (hspec t).1
  have hdiag (i : Fin 5) : 0 < L t i i := (hspec t).2.1 i
  have hunit : IsUnit (L t).det := isUnit_iff_ne_zero.mpr (htri.det_ne_zero_iff.mpr fun i => (hdiag i).ne')
  have hL : I * L t = 1 := Matrix.nonsing_inv_mul _ hunit
  have hR : L t * I = 1 := Matrix.mul_nonsing_inv _ hunit
  have hI : I.IsLowerTriangular := by
    let := ((L t).isUnit_iff_isUnit_det.mpr hunit).invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular htri
  have hdtri : (velocity L t).IsLowerTriangular := by
    intro i j hij
    have h : (fun s => L s i j) = fun _ => 0 := funext fun s => (hspec s).1 hij
    simp [velocity, h]
  have hWdiag (i : Fin 5) : W i i = deriv (fun s => Real.log (L s i i)) t := by
    have hii : I i i * L t i i = 1 := by
      rw [← mul_diag_of_lower hI htri, hL, Matrix.one_apply_eq]
    rw [((hl i i).differentiable (by simp) t).hasDerivAt.log (hdiag i).ne' |>.deriv]
    apply (eq_div_iff (hdiag i).ne').mpr
    change (I * velocity L t) i i * L t i i = _
    rw [mul_diag_of_lower hI hdtri]
    change I i i * velocity L t i i * L t i i = velocity L t i i
    linear_combination (velocity L t i i) * hii
  have hLL : A = fun s => L s * (L s).transpose := funext fun s => (hspec s).2.2.symm
  have hdA : velocity A t = velocity L t * (L t).transpose + L t * (velocity L t).transpose := by
    conv_lhs => rw [hLL]
    exact velocity_mul hl (fun i j => hl j i) t
  have hv : velocity L t = L t * W := by change _ = L t * (I * _); rw [← Matrix.mul_assoc, hR, one_mul]
  have hhead : A t = L t*(L t).transpose := (hspec t).2.2.symm
  have hV : velocity A t = L t*(W + W.transpose)*(L t).transpose := by
    rw [hdA, hv, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hlt : (L t).transpose * I.transpose = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hil : I.transpose * (L t).transpose = 1 := by rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  have hInv : (A t)⁻¹ = I.transpose*I := by
    apply Matrix.inv_eq_left_inv
    rw [hhead, Matrix.mul_assoc, ← Matrix.mul_assoc I, hL, one_mul, hil]
  have hred : speedSq A t = ((W+W.transpose)^2).trace / 4 := by
    unfold speedSq
    rw [hInv, hV]
    have he : I.transpose*I * (L t*(W+W.transpose)*(L t).transpose) =
        I.transpose*(W+W.transpose)*(L t).transpose := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc I, ← Matrix.mul_assoc I, hL, one_mul,
        Matrix.mul_assoc]
    rw [he, Matrix.trace_mul_pow_comm _ _ 2, ← Matrix.mul_assoc, hlt, one_mul]
  let S := W + W.transpose
  have hs : (S^2).trace = ∑ i, ∑ j, (S i j)^2 := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [S, Matrix.add_apply, Matrix.transpose_apply]
    ring
  refine ⟨hI.mul hdtri,hv,hWdiag,?_⟩
  rw [hred]
  change 4*((S^2).trace/4) = _
  rw [hs]
  change 4*((∑ i : Fin 5, ∑ j : Fin 5, (S i j)^2)/4) = ∑ i : Fin 5, ∑ j : Fin 5, (W i j + W j i)^2
  simp only [S,Matrix.add_apply,Matrix.transpose_apply]
  ring

theorem chol_speed_bound {A : ℝ → M} (ha : Smooth A) (hp : ∀ t, (A t).PosDef) (t : ℝ) :
    (∑ i, (deriv (fun s => Real.log (Cholesky.factor (A s) i i)) t)^2) ≤ speedSq A t := by
  let W := cholBody A t
  let S := W + W.transpose
  obtain ⟨_,_,hWdiag,hs⟩ := chol_body_spec ha hp t
  change 4 * speedSq A t = ∑ i : Fin 5, ∑ j : Fin 5, (W i j + W j i)^2 at hs
  have hd (i : Fin 5) : (S i i)^2 = 4*(W i i)^2 := by dsimp [S]; ring
  have h := sum_diag_le S
  simp only [hd, ← Finset.mul_sum] at h
  simp only [← hWdiag]
  change (∑ i, (W i i)^2) ≤ _
  simp only [S, Matrix.add_apply, Matrix.transpose_apply] at h
  linarith

private theorem speed_continuous {A : ℝ → M} (ha : Smooth A) (hp : ∀ t, (A t).PosDef) :
    Continuous (speedSq A) := by
  have hA : Continuous A := continuous_matrix fun i j => (ha i j).continuous
  have hv : Continuous (velocity A) := continuous_matrix fun i j => (ha i j).continuous_deriv_one
  have hinv : Continuous (fun t => (A t)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (continuousAt_matrix_inv (A t) (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hp t).det_pos.ne')).comp hA.continuousAt
  exact ((hinv.mul hv).pow 2).matrix_trace.div_const 4

/-- Any C¹ SPD path from the identity to a diagonal matrix has length at least the
Euclidean norm of the endpoint log-eigenvalues divided by two. -/
theorem diagonal_lower_bound {A : ℝ → M} (ha : Smooth A) (hp : ∀ t, (A t).PosDef)
    {v : Fin 5 → ℝ} (hv : ∀ i, 0 < v i) (h0 : A 0 = 1) (h1 : A 1 = Matrix.diagonal v) :
    Real.sqrt (∑ i, (Real.log (v i) / 2)^2) ≤ length A := by
  let d (i : Fin 5) := Real.log (v i) / 2
  let N := Real.sqrt (∑ i, (d i)^2)
  let f (t : ℝ) (i : Fin 5) := Real.log (Cholesky.factor (A t) i i)
  have hf (i : Fin 5) : ContDiff ℝ 1 (fun t => f t i) :=
    (Cholesky.factor_smooth ha hp i i).log (fun t => ((Cholesky.factor_spec (A t) (hp t)).2.1 i).ne')
  let df (t : ℝ) (i : Fin 5) := deriv (fun s => f s i) t
  have h0' (i : Fin 5) : f 0 i = 0 := by
    change Real.log (Cholesky.factor (A 0) i i) = 0
    rw [h0, ← Matrix.diagonal_one, Cholesky.factor_diagonal]; simp
  have h1' (i : Fin 5) : f 1 i = d i := by
    simp [f, h1, Cholesky.factor_diagonal, d, Real.log_sqrt (hv i).le]
  have hsum (t : ℝ) : HasDerivAt (fun s => ∑ i, d i * f s i) (∑ i, d i * df t i) t :=
    HasDerivAt.fun_sum (fun i _ => ((hf i).differentiable (by simp) t).hasDerivAt.const_mul (d i))
  have hC : Continuous (fun t => ∑ i, d i * df t i) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hf i).continuous_deriv_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hsum t) (hC.intervalIntegrable _ _)
  have hs : N ^ 2 = ∑ i, d i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hL : 0 ≤ length A := intervalIntegral.integral_nonneg_of_forall zero_le_one fun t => Real.sqrt_nonneg _
  have hupper : (∫ t in (0 : ℝ)..1, ∑ i, d i * df t i) ≤ N * length A := by
    rw [length, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hC.intervalIntegrable _ _)
      ((continuous_const.mul (speed_continuous ha hp).sqrt).intervalIntegrable _ _)
    intro t _
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ d (df t)).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (chol_speed_bound ha hp t)) (Real.sqrt_nonneg _))
  rw [hFTC] at hupper
  simp only [h1', h0', mul_zero, Finset.sum_const_zero, sub_zero, ← sq, ← hs] at hupper
  change N ≤ length A
  by_cases hz : N = 0
  · simpa [hz] using hL
  · exact le_of_mul_le_mul_left (a := N) (by simpa [sq] using hupper)
      (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))

private theorem smooth_mul {A B : ℝ → M} (ha : Smooth A) (hb : Smooth B) :
    Smooth (fun t => A t * B t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun k _ => (ha i k).mul (hb k j))

private theorem smooth_const (C : M) : Smooth (fun _ => C) := fun _ _ => contDiff_const

private theorem velocity_const (Q : M) (t : ℝ) : velocity (fun _ => Q) t = 0 := by
  ext i j
  simp [velocity]

def rotate (Q : unitary M) (A : ℝ → M) (t : ℝ) : M := Unitary.conjStarAlgAut ℝ M Q (A t)

theorem rotate_smooth {A : ℝ → M} (Q : unitary M) (ha : Smooth A) :
    Smooth (rotate Q A) := by
  unfold rotate
  simp only [Unitary.conjStarAlgAut_apply]
  exact smooth_mul (smooth_mul (smooth_const (Q : M)) ha) (smooth_const (star (Q : M)))

theorem rotate_pos {A : ℝ → M} (Q : unitary M) (hp : ∀ t, (A t).PosDef) (t : ℝ) :
    (rotate Q A t).PosDef :=
  (hp t).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit Unitary.isUnit_coe)

private theorem rotate_velocity {A : ℝ → M} (Q : unitary M) (ha : Smooth A) (t : ℝ) :
    velocity (rotate Q A) t = Unitary.conjStarAlgAut ℝ M Q (velocity A t) := by
  have h₁ := velocity_mul (smooth_const (Q : M)) ha t
  have h₂ := velocity_mul (smooth_mul (smooth_const (Q : M)) ha) (smooth_const (star (Q : M))) t
  unfold rotate
  simp only [Unitary.conjStarAlgAut_apply]
  simpa only [h₁, velocity_const, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add] using h₂

theorem rotate_speed {A : ℝ → M} (Q : unitary M) (ha : Smooth A)
    (hp : ∀ t, (A t).PosDef) (t : ℝ) : speedSq (rotate Q A) t = speedSq A t := by
  let φ := Unitary.conjStarAlgAut ℝ M Q
  have hinv : (rotate Q A t)⁻¹ = φ (A t)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change φ (A t) * φ (A t)⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ ((hp t).det_pos.ne'.isUnit), map_one]
  unfold speedSq
  rw [hinv, rotate_velocity Q ha]
  change ((φ ((A t)⁻¹) * φ (velocity A t)) ^ 2).trace / 4 = _
  rw [← map_mul, ← map_pow, show φ = Unitary.conjStarAlgAut ℝ M Q by rfl,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp

private theorem rotate_length {A : ℝ → M} (Q : unitary M) (ha : Smooth A)
    (hp : ∀ t, (A t).PosDef) : length (rotate Q A) = length A :=
  intervalIntegral.integral_congr fun t _ => congrArg Real.sqrt (rotate_speed Q ha hp t)

/-- The matrix-log radius from the identity in the normalized trace metric. -/
def radius (G : M) : ℝ := Real.sqrt (SpectralEnergy.logEnergy G / 2)

theorem radius_eq {G : M} (hG : G.PosDef) :
    radius G = Real.sqrt (∑ i, (Real.log (hG.isHermitian.eigenvalues i) / 2)^2) := by
  unfold radius SpectralEnergy.logEnergy
  rw [hG.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal,
    Function.comp_apply, Pi.pow_apply, RCLike.ofReal_real_eq_id, id_eq, div_pow, Finset.sum_div]
  congr 1
  ring

/-- Every C¹ SPD path out of the identity costs at least the log radius of its endpoint. -/
theorem identity_distance_lower_bound {A : ℝ → M} (ha : Smooth A) (hp : ∀ t, (A t).PosDef)
    (h0 : A 0 = 1) : radius (A 1) ≤ length A := by
  let h := (hp 1).isHermitian
  let Q := star h.eigenvectorUnitary
  have hb : rotate Q A 1 = Matrix.diagonal h.eigenvalues := by
    simpa only [rotate, Q, RCLike.ofReal_real_eq_id, Function.id_comp] using h.conjStarAlgAut_star_eigenvectorUnitary
  have hstart : rotate Q A 0 = 1 := by rw [rotate, h0, map_one]
  rw [radius_eq (hp 1), ← rotate_length Q ha hp]
  exact diagonal_lower_bound (rotate_smooth Q ha) (rotate_pos Q hp) ((hp 1).eigenvalues_pos) hstart hb

private def diagPath (v : Fin 5 → ℝ) (s : ℝ) : M := diagonal (fun i => Real.exp (s * Real.log (v i)))

private theorem diagPath_smooth (v : Fin 5 → ℝ) : Smooth (diagPath v) := by
  intro i j
  by_cases h : i = j <;> simp [diagPath, h] <;> fun_prop

private theorem diagPath_velocity (v : Fin 5 → ℝ) (t : ℝ) : velocity (diagPath v) t =
    Matrix.diagonal (fun i => Real.log (v i) * Real.exp (t * Real.log (v i))) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [velocity, diagPath, Matrix.diagonal_apply_eq]
    apply (((hasDerivAt_id t).mul_const (Real.log (v i))).exp.deriv).trans
    dsimp
    ring
  · simp [velocity, diagPath, h]

private theorem diagPath_speed (v : Fin 5 → ℝ) (t : ℝ) :
    speedSq (diagPath v) t = ∑ i, (Real.log (v i) / 2)^2 := by
  have hinv : (diagPath v t)⁻¹ = diagonal (fun i => (Real.exp (t * Real.log (v i)))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    simp [diagPath, ← Matrix.diagonal_one]
  simp only [speedSq, diagPath_velocity, hinv, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- The actual real matrix power, obtained from the self-adjoint functional calculus. -/
def powerPath (G : M) (t : ℝ) : M := cfc (fun r : ℝ => r ^ t) G

private theorem powerPath_rotate {G : M} (hG : G.PosDef) :
    powerPath G = rotate hG.isHermitian.eigenvectorUnitary (diagPath hG.isHermitian.eigenvalues) := by
  funext t
  rw [powerPath, hG.isHermitian.cfc_eq]
  unfold Matrix.IsHermitian.cfc rotate diagPath
  congr 2
  funext i
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Real.rpow_def_of_pos (hG.eigenvalues_pos i)]
  rw [mul_comm]

/-- The power path is SPD, joins the identity to the requested endpoint, has constant
speed equal to the log radius, and attains the global lower bound. -/
theorem powerPath_minimizes {G : M} (hG : G.PosDef) :
    Smooth (powerPath G) ∧ (∀ t, (powerPath G t).PosDef) ∧
    powerPath G 0 = 1 ∧ powerPath G 1 = G ∧
    (∀ t, Real.sqrt (speedSq (powerPath G) t) = radius G) ∧ length (powerPath G) = radius G ∧
    (∀ A : ℝ → M, Smooth A → (∀ t, (A t).PosDef) → A 0 = 1 → A 1 = G → length (powerPath G) ≤ length A) := by
  let v := hG.isHermitian.eigenvalues
  let Q := hG.isHermitian.eigenvectorUnitary
  have hp (t : ℝ) : (diagPath v t).PosDef := Matrix.PosDef.diagonal (fun i => Real.exp_pos _)
  have hpower := powerPath_rotate hG
  have hspeed (t : ℝ) : Real.sqrt (speedSq (powerPath G) t) = radius G := by
    rw [hpower, rotate_speed _ (diagPath_smooth _) hp t, diagPath_speed, radius_eq hG]
  have hlen : length (powerPath G) = radius G := by
    unfold length
    simp_rw [hspeed]
    simp
  refine ⟨hpower ▸ rotate_smooth Q (diagPath_smooth v), hpower ▸ rotate_pos Q hp, ?_, ?_,
    hspeed, hlen, ?_⟩
  · rw [hpower, rotate, show diagPath v 0 = 1 by simp [diagPath, ← Matrix.diagonal_one], map_one]
  · rw [powerPath, show (fun r : ℝ => r ^ (1 : ℝ)) = id by funext r; simp, cfc_id ℝ G hG.isHermitian.isSelfAdjoint]
  · intro A ha hp h0 h1
    rw [hlen, ← h1]
    exact identity_distance_lower_bound ha hp h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
/-- Every real power preserves the self-duality equation, including at repeated eigenvalues. -/
theorem powerPath_preserves {G J : M} (hp : G.PosDef) (hJ : G * J * G = J) (t : ℝ) :
    powerPath G t * J * powerPath G t = J := by
  let h := hp.isHermitian
  let φ := Unitary.conjStarAlgAut ℝ M h.eigenvectorUnitary
  let K := φ.symm J
  let v := h.eigenvalues
  have hg : φ (diagonal v) = G := by
    simpa only [φ, v, RCLike.ofReal_real_eq_id, Function.id_comp] using h.spectral_theorem.symm
  have hk : φ K = J := φ.apply_symm_apply J
  have HD : diagonal v * K * diagonal v = K := by
    apply φ.injective
    rw [map_mul, map_mul]
    change φ (diagonal v) * φ K * φ (diagonal v) = φ K
    rw [hg, hk, hJ]
  have H : diagPath v t * K * diagPath v t = K := by
    ext i j
    have he := congrFun (congrFun HD i) j
    simp only [diagPath, Matrix.diagonal_mul, Matrix.mul_diagonal] at he ⊢
    by_cases hz : K i j = 0
    · simp [hz]
    have hone : v i * v j = 1 := by
      apply mul_right_cancel₀ hz
      calc
        (v i * v j) * K i j = v i * K i j * v j := by ring
        _ = 1 * K i j := he.trans (one_mul _).symm
    have heq : Real.log (v i) + Real.log (v j) = 0 := by
      rw [← Real.log_mul (hp.eigenvalues_pos i).ne' (hp.eigenvalues_pos j).ne', hone, Real.log_one]
    calc
      _ = Real.exp (t * (Real.log (v i) + Real.log (v j))) * K i j := by rw [mul_add, Real.exp_add]; ring
      _ = _ := by rw [heq]; simp
  have hf := congrFun (powerPath_rotate hp) t
  dsimp only [rotate] at hf
  change powerPath G t = φ (diagPath v t) at hf
  rw [hf, ← hk, ← map_mul, ← map_mul, H]

end
end GaussianEndpoint.SPDDistance
