import GaussianEndpoint.Lift
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two invariants of the *actual* five-dimensional bivariate lift. -/

namespace GaussianEndpoint

noncomputable section

/-- The target has covariance diag(a,b) and mean (u,v). -/
def diagonalLift (a b u v w : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  lift a⁻¹ 0 b⁻¹ a 0 b u v w

def spectralSumNumerator (a b u v w : ℝ) : ℝ :=
  (a+1)*(b+1) + (b+1)*u^2/2 + (a+1)*v^2/2 + w^2

def spectralSum (a b u v w : ℝ) : ℝ :=
  spectralSumNumerator a b u v w / Real.sqrt (a*b)

def spectralProduct (a b u v w : ℝ) : ℝ :=
  a+b+u^2+v^2 + ((1+u^2/2)^2+(w+u*v/2)^2)/a +
    ((1+v^2/2)^2+(w-u*v/2)^2)/b

/-- Second elementary symmetric coefficient, written as principal minors. -/
def principalPairs (G : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then G i i * G j j - G i j * G j i else 0

local macro "expand_lift" : tactic => `(tactic|
  simp [diagonalLift, lift, liftFactor, liftBlocks, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.of_apply])

theorem trace_sub_one_eq_product (a b u v w : ℝ) :
    (diagonalLift a b u v w).trace - 1 = spectralProduct a b u v w := by
  unfold spectralProduct
  expand_lift
  ring

set_option maxHeartbeats 3000000 in
theorem principalPairs_identity (a b u v w : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let G := diagonalLift a b u v w
    (principalPairs G + G.trace + 1) * (a*b) = (spectralSumNumerator a b u v w)^2 := by
  dsimp only
  unfold spectralSumNumerator principalPairs
  expand_lift
  field_simp [ha, hb]
  ring

theorem spectralSum_sq (a b u v w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (spectralSum a b u v w)^2 =
      principalPairs (diagonalLift a b u v w) + (diagonalLift a b u v w).trace + 1 := by
  rw [spectralSum, div_pow, Real.sq_sqrt (mul_pos ha hb).le]
  exact (div_eq_iff (mul_pos ha hb).ne').2
    (principalPairs_identity a b u v w ha.ne' hb.ne').symm

theorem spectralProduct_quadratic (a b u v w : ℝ) :
    spectralProduct a b u v w = spectralProduct a b u v 0 +
      u*v*(a⁻¹-b⁻¹)*w + (a⁻¹+b⁻¹)*w^2 := by
  unfold spectralProduct
  ring

theorem spectralSum_quadratic (a b u v w : ℝ) :
    spectralSum a b u v w = spectralSum a b u v 0 + (Real.sqrt (a*b))⁻¹*w^2 := by
  unfold spectralSum spectralSumNumerator
  ring

end
end GaussianEndpoint
