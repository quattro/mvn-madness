import GaussianEndpoint.Spectra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Star.Real

/-! Membership of the endpoint matrices in the positive-definite symmetric space,
and the Fisher normalization on horizontal tangent matrices at the identity. -/

namespace GaussianEndpoint

noncomputable section

def exchange : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 1, 0;
     0, 0, 0, 0, 1;
     0, 0, 1, 0, 0;
     1, 0, 0, 0, 0;
     0, 1, 0, 0, 0]

local macro "entries5" : tactic => `(tactic|
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [exchange, liftFactor, liftBlocks, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.of_apply] <;> ring))

private theorem factor_preserves_exchange (u v w : ℝ) :
    (liftFactor u v w).transpose * exchange * liftFactor u v w = exchange := by entries5

private theorem transpose_preserves_exchange (u v w : ℝ) :
    liftFactor u v w * exchange * (liftFactor u v w).transpose = exchange := by entries5

private theorem diagonalBlocks_preserve_exchange (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let D := liftBlocks a⁻¹ 0 b⁻¹ a 0 b
    D * exchange * D = exchange := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exchange, liftBlocks, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, ha, hb]

theorem diagonalLift_preserves_exchange (a b u v w : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    diagonalLift a b u v w * exchange * diagonalLift a b u v w = exchange := by
  let L := liftFactor u v w
  let D := liftBlocks a⁻¹ 0 b⁻¹ a 0 b
  change (L*D*L.transpose) * exchange * (L*D*L.transpose) = exchange
  calc
    _ = L*(D*(L.transpose * exchange * L)*D)*L.transpose := by simp only [Matrix.mul_assoc]
    _ = L*exchange*L.transpose := by rw [factor_preserves_exchange, diagonalBlocks_preserve_exchange a b ha hb]
    _ = exchange := transpose_preserves_exchange u v w

private theorem factor_right_inverse (u v w : ℝ) :
    liftFactor u v w * liftFactor (-u) (-v) (-w) = 1 := by entries5

theorem diagonalLift_posDef (a b u v w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (diagonalLift a b u v w).PosDef := by
  have hd : liftBlocks a⁻¹ 0 b⁻¹ a 0 b = Matrix.diagonal ![a⁻¹,b⁻¹,1,a,b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hpos : (liftBlocks a⁻¹ 0 b⁻¹ a 0 b).PosDef := by
    rw [hd, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp [ha, hb]
  have hinj : Function.Injective (liftFactor u v w).vecMul := by
    intro x y h
    have hh := congrArg (fun z => (liftFactor (-u) (-v) (-w)).vecMul z) h
    simpa only [Matrix.vecMul_vecMul, factor_right_inverse, Matrix.vecMul_one] using hh
  exact hpos.mul_mul_conjTranspose_same hinj

/-- Formula for the horizontal tangent at the standard Gaussian, using a symmetric
covariance velocity with entries `p,q,r` and a mean velocity `u,v`. -/
def horizontalTangent (p q r u v : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-p,-q,u,0,0;
     -q,-r,v,0,0;
     u,v,0,-u,-v;
     0,0,-u,p,q;
     0,0,-v,q,r]

theorem horizontalTangent_norm (p q r u v : ℝ) :
    (horizontalTangent p q r u v ^ 2).trace / 4 =
      u^2 + v^2 + (p^2 + 2*q^2 + r^2)/2 := by
  simp [horizontalTangent, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

end
end GaussianEndpoint
