import GaussianEndpoint.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Positivity

/-! Recovery of the bivariate skew coordinate from the squared midpoint lift. -/

namespace GaussianEndpoint.Midpoint

open Matrix

variable {K E : Type*} [Field K] [Field E]

/-- The first row of the actual block Cholesky lift. Its last two entries
are affine functions of the skew coordinate. -/
theorem first_row (p q r a b c u v w : K) :
    lift p q r a b c u v w 0 =
      ![p, q, p*u+q*v, q*w-u*(p*u+q*v)/2, -p*w-v*(p*u+q*v)/2] := by
  funext j
  fin_cases j <;>
    simp [lift, liftFactor, liftBlocks, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem blocks_symmetric (p q r a b c : K) :
    (liftBlocks p q r a b c).transpose = liftBlocks p q r a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lift_symmetric (p q r a b c u v w : K) :
    (lift p q r a b c u v w).transpose = lift p q r a b c u v w := by
  simp [lift, Matrix.transpose_mul, blocks_symmetric, Matrix.mul_assoc]

/-- Coefficient of the linear term in the first diagonal entry of the square. -/
def linearCoeff (p q u v : K) : K :=
  2 * (p * (v * (p*u+q*v)/2) - q * (u * (p*u+q*v)/2))

/-- Constant term in the first diagonal entry of the square. -/
def constantCoeff (p q u v : K) : K :=
  p^2 + q^2 + (p*u+q*v)^2 + (u*(p*u+q*v)/2)^2 + (v*(p*u+q*v)/2)^2

theorem square_principal (p q r a b c u v w : K) :
    ((lift p q r a b c u v w)^2 : Matrix (Fin 5) (Fin 5) K) 0 0 =
      (p^2+q^2)*w^2 + linearCoeff p q u v*w + constantCoeff p q u v := by
  have symm (i : Fin 5) : lift p q r a b c u v w i 0 = lift p q r a b c u v w 0 i :=
    congrFun (congrFun (lift_symmetric p q r a b c u v w) 0) i
  simp only [pow_two, Matrix.mul_apply, symm, first_row, Fin.sum_univ_succ]
  simp [linearCoeff, constantCoeff]
  ring

/-- A positive first precision entry makes the quadratic leading coefficient positive. -/
theorem leading_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp : 0 < p) (q : F) : 0 < p^2 + q^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg q)

/-- The first bottom row of the lower-left block is the first row of
`(w J - μ μᵀ/2) Θ`. -/
theorem lower_left (p q r a b c u v w : K) :
    lift p q r a b c u v w 3 0 = -(u^2)/2*p+(w-u*v/2)*q ∧
    lift p q r a b c u v w 3 1 = -(u^2)/2*q+(w-u*v/2)*r := by
  constructor <;> simp [lift, liftFactor, liftBlocks, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Inverting the endpoint precision block recovers the endpoint skew
from two lower-left entries. -/
theorem recover_skew (p q r a b c u v w : K) (hdet : p*r-q^2 ≠ 0) :
    w = (p * lift p q r a b c u v w 3 1 - q * lift p q r a b c u v w 3 0) /
      (p*r-q^2) + u*v/2 := by
  rw [(lower_left p q r a b c u v w).1, (lower_left p q r a b c u v w).2]
  apply sub_eq_iff_eq_add.mp
  apply (eq_div_iff hdet).mpr
  ring

/-- Gaussian coordinates in the base field. The two symmetric blocks are
the precision and covariance, followed by the two entries of the mean. -/
structure Coordinates (F : Type*) where
  p : F
  q : F
  r : F
  a : F
  b : F
  c : F
  u : F
  v : F

variable [Algebra K E]

/-- A representative of a base-field Gaussian with skew in an extension field. -/
def Coordinates.liftOver (m : Coordinates K) (w : E) : Matrix (Fin 5) (Fin 5) E :=
  let f := algebraMap K E
  lift (f m.p) (f m.q) (f m.r) (f m.a) (f m.b) (f m.c) (f m.u) (f m.v) w

open Polynomial

/-- A polynomial over the field of endpoint and midpoint coordinates
whose zero is the actual midpoint skew. -/
noncomputable def midpointPolynomial (m : Coordinates K) (targetPrecision₀₀ : K) : K[X] :=
  C (m.p^2+m.q^2)*X^2 + C (linearCoeff m.p m.q m.u m.v)*X +
    C (constantCoeff m.p m.q m.u m.v - targetPrecision₀₀)

theorem midpointPolynomial_coeff_two (m : Coordinates K) (t : K) :
    (midpointPolynomial m t).coeff 2 = m.p^2+m.q^2 := by
  simp only [midpointPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

theorem midpointPolynomial_aeval (m : Coordinates K) (t : K) (η : E) :
    aeval η (midpointPolynomial m t) =
      (m.liftOver η ^ 2) 0 0 - algebraMap K E t := by
  simp [midpointPolynomial, Coordinates.liftOver, square_principal, linearCoeff, constantCoeff, map_ofNat]
  ring

/-- Only one principal entry of the square is needed to force algebraicity. -/
theorem midpoint_skew_algebraic (m : Coordinates K) (t : K) (η : E)
    (hlead : m.p^2+m.q^2 ≠ 0) (hsq : (m.liftOver η ^ 2) 0 0 = algebraMap K E t) :
    IsAlgebraic K η := by
  refine ⟨midpointPolynomial m t, ?_, ?_⟩
  · intro h
    apply hlead
    rw [← midpointPolynomial_coeff_two m t, h, coeff_zero]
  · rw [midpointPolynomial_aeval, hsq, sub_self]

private theorem matrix_mul_algebraic {A B : Matrix (Fin 5) (Fin 5) E}
    (hA : ∀ i j, IsAlgebraic K (A i j)) (hB : ∀ i j, IsAlgebraic K (B i j))
    (i j : Fin 5) : IsAlgebraic K ((A * B) i j) := by
  change (∑ k, A i k * B k j) ∈ Subalgebra.algebraicClosure K E
  exact (Subalgebra.algebraicClosure K E).sum_mem fun k _ ↦ (hA i k).mul (hB k j)

private theorem factor_algebraic (m : Coordinates K) (η : E) (hη : IsAlgebraic K η)
    (i j : Fin 5) : IsAlgebraic K
      (liftFactor (algebraMap K E m.u) (algebraMap K E m.v) η i j) := by
  let f := algebraMap K E
  have hu := isAlgebraic_algebraMap (A := E) m.u
  have hv := isAlgebraic_algebraMap (A := E) m.v
  have htwo : IsAlgebraic K (2 : E)⁻¹ := (isAlgebraic_natCast (R := K) (A := E) 2).inv
  have huv : IsAlgebraic K (f m.u*f m.v/2) := by
    simpa only [div_eq_mul_inv, f] using (hu.mul hv).mul htwo
  have huu : IsAlgebraic K (-(f m.u)^2/2) := by
    simpa only [div_eq_mul_inv, f] using (hu.pow 2).neg.mul htwo
  have hvv : IsAlgebraic K (-(f m.v)^2/2) := by
    simpa only [div_eq_mul_inv, f] using (hv.pow 2).neg.mul htwo
  have hleft := hη.sub huv
  have hright := hη.neg.sub huv
  have hnu := hu.neg
  have hnv := hv.neg
  have hzero : IsAlgebraic K (0 : E) := isAlgebraic_zero
  have hone : IsAlgebraic K (1 : E) := isAlgebraic_one
  fin_cases i <;> fin_cases j <;> assumption

private theorem blocks_algebraic (m : Coordinates K) (i j : Fin 5) :
    IsAlgebraic K
      (liftBlocks (algebraMap K E m.p) (algebraMap K E m.q) (algebraMap K E m.r)
        (algebraMap K E m.a) (algebraMap K E m.b) (algebraMap K E m.c) i j) := by
  have hzero : IsAlgebraic K (0 : E) := isAlgebraic_zero
  have hone : IsAlgebraic K (1 : E) := isAlgebraic_one
  fin_cases i <;> fin_cases j <;> first | assumption | exact isAlgebraic_algebraMap _

/-- After adjoining the midpoint skew all entries of the lift are algebraic. -/
theorem liftOver_algebraic (m : Coordinates K) (η : E) (hη : IsAlgebraic K η)
    (i j : Fin 5) : IsAlgebraic K (m.liftOver η i j) :=
  matrix_mul_algebraic
    (matrix_mul_algebraic (factor_algebraic m η hη) (blocks_algebraic m))
    (fun k l ↦ factor_algebraic m η hη l k) i j

/-- From the squared-lift identity, the endpoint skew is algebraic over
any field containing the Gaussian endpoint and midpoint coordinates. -/
theorem endpoint_skew_algebraic (m t : Coordinates K) (η w : E)
    (hlead : m.p^2+m.q^2 ≠ 0) (hdet : t.p*t.r-t.q^2 ≠ 0)
    (hsq : m.liftOver η ^ 2 = t.liftOver w) : IsAlgebraic K w := by
  let f := algebraMap K E
  have h₀ : (m.liftOver η ^ 2) 0 0 = f t.p := by
    rw [hsq]
    simp [Coordinates.liftOver, first_row, f]
  have hη := midpoint_skew_algebraic m t.p η hlead h₀
  have hH := liftOver_algebraic m η hη
  have hG (i j : Fin 5) : IsAlgebraic K (t.liftOver w i j) := by
    rw [← hsq, pow_two]
    exact matrix_mul_algebraic hH hH i j
  have hd : f t.p*f t.r - (f t.q)^2 ≠ 0 := by
    simpa only [map_sub, map_mul, map_pow] using (map_ne_zero f).mpr hdet
  have hrec := recover_skew (f t.p) (f t.q) (f t.r) (f t.a) (f t.b) (f t.c)
    (f t.u) (f t.v) w hd
  change w = (f t.p * t.liftOver w 3 1 - f t.q * t.liftOver w 3 0) /
    (f t.p * f t.r - (f t.q)^2) + f t.u * f t.v / 2 at hrec
  rw [hrec]
  change IsAlgebraic K ((_ / (f t.p * f t.r - (f t.q)^2)) + _)
  rw [div_eq_mul_inv]
  exact (((isAlgebraic_algebraMap t.p).mul (hG 3 1)).sub
    ((isAlgebraic_algebraMap t.q).mul (hG 3 0))).mul
      (((isAlgebraic_algebraMap t.p).mul (isAlgebraic_algebraMap t.r)).sub
      ((isAlgebraic_algebraMap t.q).pow 2)).inv |>.add
        (by simpa only [map_div₀, map_mul, map_ofNat] using
          (isAlgebraic_algebraMap (A := E) (t.u*t.v/2)))

/-- A transcendental endpoint skew rules out a midpoint represented by
Gaussian coordinates in the base field. -/
theorem no_midpoint_of_transcendental (t : Coordinates K) (w : E)
    (hdet : t.p*t.r-t.q^2 ≠ 0) (hw : Transcendental K w) :
    ¬ ∃ (m : Coordinates K) (η : E),
        m.p^2+m.q^2 ≠ 0 ∧ m.liftOver η ^ 2 = t.liftOver w := by
  rintro ⟨m, η, hlead, hsq⟩
  exact hw (endpoint_skew_algebraic m t η w hlead hdet hsq)

end GaussianEndpoint.Midpoint
