import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block

/-! A differentiable positive-diagonal Cholesky factor in a prescribed ordered basis.
The recursion has nonvanishing pivots on the positive-definite cone. -/
namespace GaussianEndpoint.Cholesky

open Matrix
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def pivot {n : ℕ} (G : Mat (n+1)) := Real.sqrt (G 0 0)
private def col {n : ℕ} (G : Mat (n+1)) (i : Fin n) := G i.succ 0 / pivot G
private def schur {n : ℕ} (G : Mat (n+1)) : Mat n := fun i j =>
  G i.succ j.succ - col G i * col G j

private def join {n : ℕ} (x : ℝ) (y : Fin n → ℝ) (T : Mat n) : Mat (n+1) :=
  Matrix.of (Fin.cons (Fin.cons x (fun _ => 0)) (fun i => Fin.cons (y i) (T i)))

/-- Cholesky factor, with diagonal the positive square roots of successive Schur pivots. -/
def factor : {n : ℕ} → Mat n → Mat n
  | 0, _ => 0
  | _ + 1, G => join (pivot G) (col G) (factor (schur G))

private theorem schur_pos {n : ℕ} {G : Mat (n+1)} (hG : G.PosDef) : (schur G).PosDef := by
  let E : Matrix (Fin (n+1)) (Fin n) ℝ := Matrix.of (Fin.cons (fun j => -(G j.succ 0 / G 0 0)) (fun i => (1 : Mat n) i))
  have hfun (v : Fin n → ℝ) (i : Fin n) : E.mulVec v i.succ = v i := by
    change (1 : Mat n).mulVec v i = v i
    rw [Matrix.one_mulVec]
  have hi : Function.Injective E.mulVec := by
    intro v w h
    funext i
    rw [← hfun v i, ← hfun w i, h]
  have he := hG.conjTranspose_mul_mul_same hi
  have h0 : 0 < G 0 0 := hG.diag_pos
  have hmul : E.conjTranspose * G * E = schur G := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, E,
      Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, star_trivial]
    simp [Matrix.one_apply, schur, col, pivot]
    have hsym : G 0 j.succ = G j.succ 0 := by simpa using hG.isHermitian.apply j.succ 0
    rw [hsym]
    have hs := Real.sq_sqrt h0.le
    have hn := (Real.sqrt_pos.mpr h0).ne'
    field_simp
    nlinarith only [congrArg (fun x => G i.succ 0 * G j.succ 0 * x) hs]
  rwa [hmul] at he

theorem factor_spec {n : ℕ} (G : Mat n) (hG : G.PosDef) :
    (factor G).IsLowerTriangular ∧ (∀ i, 0 < factor G i i) ∧ factor G * (factor G).transpose = G := by
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨htri, hdiag, hmul⟩ := ih (schur G) (schur_pos hG)
    have h0 : 0 < G 0 0 := hG.diag_pos
    have hp : 0 < pivot G := Real.sqrt_pos.mpr h0
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      change i < j at h
      revert h
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (lt_irrefl _ h).elim
        · intro _; simp [factor, join]
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (Fin.not_lt_zero _ h).elim
        · intro h; exact htri (Fin.succ_lt_succ_iff.mp h)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [factor, join] using hp
      · simpa [factor, join] using hdiag j
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa [factor, join, Matrix.mul_apply, Fin.sum_univ_succ, sq, pivot] using Real.sq_sqrt h0.le
      · have hs : G j.succ 0 = G 0 j.succ := by simpa using hG.isHermitian.apply 0 j.succ
        simp [factor, join, col, hs]
        field_simp
      · simp [factor, join, col, hp.ne']
      · have hh := congrFun (congrFun hmul i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, schur] at hh
        simp [factor, join, hh]

theorem factor_diagonal {n : ℕ} (v : Fin n → ℝ) :
    factor (Matrix.diagonal v) = Matrix.diagonal (fun i => Real.sqrt (v i)) := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    have hcol (i : Fin n) : col (Matrix.diagonal v) i = 0 := by
      simp [col, Fin.succ_ne_zero]
    have hS : schur (Matrix.diagonal v) = Matrix.diagonal (fun i => v i.succ) := by
      ext i j
      simp [schur, hcol, Matrix.diagonal_apply]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [factor, join, pivot, hcol, hS, ih, Matrix.diagonal_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

/-- Along any C¹ SPD path all Cholesky entries are C¹. -/
theorem factor_smooth {n : ℕ} {G : ℝ → Mat n} (hg : ∀ i j, ContDiff ℝ 1 (fun t => G t i j))
    (hp : ∀ t, (G t).PosDef) :
    ∀ i j, ContDiff ℝ 1 (fun t => factor (G t) i j) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have h0 (t : ℝ) : 0 < G t 0 0 := (hp t).diag_pos
    have hd : ContDiff ℝ 1 (fun t => pivot (G t)) := (hg 0 0).sqrt (fun t => (h0 t).ne')
    have hc (i : Fin n) : ContDiff ℝ 1 (fun t => col (G t) i) :=
      (hg i.succ 0).div hd (fun t => (Real.sqrt_pos.mpr (h0 t)).ne')
    have hS (i j : Fin n) : ContDiff ℝ 1 (fun t => schur (G t) i j) :=
      (hg i.succ j.succ).sub ((hc i).mul (hc j))
    have hrec := ih hS (fun t => schur_pos (hp t))
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa [factor, join] using hd
    · simpa [factor, join] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)))
    · simpa [factor, join] using hc i
    · simpa [factor, join] using hrec i j

end
end GaussianEndpoint.Cholesky
