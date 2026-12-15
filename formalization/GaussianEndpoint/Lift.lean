import Mathlib.LinearAlgebra.Matrix.Notation

/-! The bivariate block Cholesky lift, in the coordinate order of the paper. -/

namespace GaussianEndpoint

variable {K : Type*} [Field K]

/-- The lower triangular factor for mean `(u,v)` and skew coordinate `w`. -/
def liftFactor (u v w : K) : Matrix (Fin 5) (Fin 5) K :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     u, v, 1, 0, 0;
     -(u^2)/2, w-u*v/2, -u, 1, 0;
     -w-u*v/2, -(v^2)/2, -v, 0, 1]

/-- The middle factor has precision, one, and covariance as diagonal blocks. -/
def liftBlocks (p q r a b c : K) : Matrix (Fin 5) (Fin 5) K :=
  !![p, q, 0, 0, 0;
     q, r, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, a, b;
     0, 0, 0, b, c]

/-- The manuscript's `G(w)`; for a Gaussian the two outside blocks are inverse. -/
def lift (p q r a b c u v w : K) : Matrix (Fin 5) (Fin 5) K :=
  liftFactor u v w * liftBlocks p q r a b c * (liftFactor u v w).transpose

end GaussianEndpoint
