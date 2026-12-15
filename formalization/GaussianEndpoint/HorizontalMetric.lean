import GaussianEndpoint.LiftGeometry

/-! The lifted trace metric at an arbitrary bivariate endpoint, in covariance and mean
coordinates. The extra term is a positive quadratic in the skew velocity. -/
namespace GaussianEndpoint.HorizontalMetric

open Matrix
noncomputable section
private abbrev M := Matrix (Fin 5) (Fin 5) ℝ

def sym2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, c]

/-- The Fisher metric in covariance coordinates. -/
def fisherSpeedSq (p q r h z i j k : ℝ) : ℝ :=
  p*h^2 + 2*q*h*z + r*z^2 + (((sym2 p q r * sym2 i j k)^2).trace)/2

/-- Affine-invariant trace metric with the paper's normalization. -/
def traceSpeedSq (G V : M) : ℝ := ((G⁻¹ * V)^2).trace / 4

/-- The derivative of the Cholesky factor for mean velocity (h,z) and skew velocity dw. -/
def factorVelocity (u v h z dw : ℝ) : M :=
  !![0,0,0,0,0;
     0,0,0,0,0;
     h,z,0,0,0;
     -u*h,dw-(v*h+u*z)/2,-h,0,0;
     -dw-(v*h+u*z)/2,-v*z,-z,0,0]

/-- The differentiated precision-covariance blocks, with P' = -P Σ' P. -/
def blockVelocity (p q r i j k : ℝ) : M :=
  let B := -(sym2 p q r * sym2 i j k * sym2 p q r)
  !![B 0 0,B 0 1,0,0,0;
     B 1 0,B 1 1,0,0,0;
     0,0,0,0,0;
     0,0,0,i,j;
     0,0,0,j,k]

/-- Tangent matrix to L D Lᵀ by the product rule. -/
def liftVelocity (p q r a b c u v w h z dw i j k : ℝ) : M :=
  let L := liftFactor u v w
  let D := liftBlocks p q r a b c
  let L' := factorVelocity u v h z dw
  L' * D * L.transpose + L * blockVelocity p q r i j k * L.transpose + L * D * L'.transpose

/-- Fiber velocity in moving Cholesky coordinates. -/
def verticalSpeed (u v h z dw : ℝ) : ℝ := dw + (u*z - v*h)/2

private def bodyFactor (h z d : ℝ) : M :=
  !![0,0,0,0,0; 0,0,0,0,0; h,z,0,0,0; 0,d,-h,0,0; -d,0,-z,0,0]

private def bodyVelocity (p q r h z d i j k : ℝ) : M :=
  !![-(i*p+j*q),-(i*q+j*r),h,0,-d;
     -(j*p+k*q),-(j*q+k*r),z,d,0;
     p*h+q*z,q*h+r*z,0,-h,-z;
     0,(p*r-q^2)*d,-(p*h+q*z),p*i+q*j,p*j+q*k;
     -(p*r-q^2)*d,0,-(q*h+r*z),q*i+r*j,q*j+r*k]

local macro "entries" : tactic => `(tactic|
  (ext x y; fin_cases x <;> fin_cases y <;>
    simp [liftFactor, liftBlocks, bodyFactor, bodyVelocity, blockVelocity, factorVelocity,
      sym2, Matrix.vecHead, Matrix.vecTail, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, verticalSpeed]))

private theorem factor_inv_left (u v w : ℝ) : liftFactor (-u) (-v) (-w) * liftFactor u v w = 1 := by
  entries <;> ring

private theorem factor_body (u v w h z dw : ℝ) :
    factorVelocity u v h z dw = liftFactor u v w * bodyFactor h z (verticalSpeed u v h z dw) := by
  entries <;> ring

private theorem inverse_entries {p q r a b c : ℝ} (hinv : sym2 a b c * sym2 p q r = 1) :
    a*p+b*q=1 ∧ a*q+b*r=0 ∧ b*p+c*q=0 ∧ b*q+c*r=1 := by
  have h (i j : Fin 2) := congrFun (congrFun hinv i) j
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sym2, Matrix.mul_apply, Fin.sum_univ_succ] using h 0 0
  · simpa [sym2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h 0 1
  · simpa [sym2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h 1 0
  · simpa [sym2, Matrix.mul_apply, Fin.sum_univ_succ] using h 1 1

private theorem inverse_blocks {p q r a b c : ℝ} (hinv : sym2 a b c * sym2 p q r = 1) :
    liftBlocks a b c p q r * liftBlocks p q r a b c = 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := inverse_entries hinv
  entries <;> grobner

private theorem bodyVelocity_identity {p q r a b c : ℝ} (hinv : sym2 a b c * sym2 p q r = 1)
    (h z d i j k : ℝ) :
    let D := liftBlocks p q r a b c
    let T := bodyFactor h z d
    T*D + blockVelocity p q r i j k + D*T.transpose = D * bodyVelocity p q r h z d i j k := by
  dsimp only
  obtain ⟨h₁,h₂,h₃,h₄⟩ := inverse_entries hinv
  entries <;> grobner

private theorem body_norm (p q r h z d i j k : ℝ) :
    ((bodyVelocity p q r h z d i j k)^2).trace / 4 =
      fisherSpeedSq p q r h z i j k + (p*r-q^2)*d^2 := by
  simp [fisherSpeedSq, sym2, bodyVelocity, Matrix.trace, Matrix.diag, pow_two,
    Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- At every invertible covariance, the trace norm of the lifted tangent splits into
the Fisher norm and a single square. -/
theorem metric_decomposition {p q r a b c : ℝ} (hinv : sym2 a b c * sym2 p q r = 1)
    (u v w h z dw i j k : ℝ) :
    traceSpeedSq (lift p q r a b c u v w) (liftVelocity p q r a b c u v w h z dw i j k) =
      fisherSpeedSq p q r h z i j k + (p*r - q^2)*(verticalSpeed u v h z dw)^2 := by
  let L := liftFactor u v w
  let I := liftFactor (-u) (-v) (-w)
  let D := liftBlocks p q r a b c
  let Di := liftBlocks a b c p q r
  let T := bodyFactor h z (verticalSpeed u v h z dw)
  let B := bodyVelocity p q r h z (verticalSpeed u v h z dw) i j k
  have hL : I * L = 1 := factor_inv_left ..
  have hLt : L.transpose * I.transpose = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hD : Di * D = 1 := inverse_blocks hinv
  have hLi : L * I = 1 := mul_eq_one_comm.mp hL
  have hLit : I.transpose * L.transpose = 1 := by rw [← Matrix.transpose_mul, hLi, Matrix.transpose_one]
  have hinvG : (L * D * L.transpose)⁻¹ = I.transpose * Di * I := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = I.transpose * (Di*(I*L)*D) * L.transpose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL, mul_one, hD, mul_one, hLit]
  have hV : liftVelocity p q r a b c u v w h z dw i j k = L * (D*B) * L.transpose := by
    have hf : factorVelocity u v h z dw = L*T := factor_body ..
    have hb := bodyVelocity_identity hinv h z (verticalSpeed u v h z dw) i j k
    unfold liftVelocity
    dsimp only
    rw [hf, Matrix.transpose_mul]
    change L*T*D*L.transpose + L*blockVelocity p q r i j k*L.transpose +
      L*D*(T.transpose*L.transpose) = _
    calc
      _ = L * (T*D + blockVelocity p q r i j k + D*T.transpose) * L.transpose := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hb]
  have hred : (L*D*L.transpose)⁻¹ * liftVelocity p q r a b c u v w h z dw i j k =
      I.transpose*B*L.transpose := by
    rw [hinvG, hV]
    calc
      _ = I.transpose * (Di*(I*L)*D) * B * L.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, mul_one, hD, mul_one]
  unfold traceSpeedSq
  change (((L * D * L.transpose)⁻¹ * liftVelocity p q r a b c u v w h z dw i j k) ^ 2).trace / 4 = _
  rw [hred, Matrix.trace_mul_pow_comm _ _ 2, ← Matrix.mul_assoc, hLt, one_mul]
  exact body_norm ..

/-- The unique skew velocity above a given Gaussian tangent for which speeds agree. -/
theorem horizontal_iff {p q r a b c : ℝ} (hinv : sym2 a b c * sym2 p q r = 1)
    (hpos : (sym2 p q r).PosDef) (u v w h z dw i j k : ℝ) :
    traceSpeedSq (lift p q r a b c u v w) (liftVelocity p q r a b c u v w h z dw i j k) =
      fisherSpeedSq p q r h z i j k ↔ dw = (v*h - u*z)/2 := by
  rw [metric_decomposition hinv]
  have hd : 0 < p*r-q^2 := by simpa [sym2, Matrix.det_fin_two, sq] using hpos.det_pos
  simp only [add_eq_left, mul_eq_zero, hd.ne', false_or, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, verticalSpeed]
  constructor <;> intro h <;> linarith

end
end GaussianEndpoint.HorizontalMetric
