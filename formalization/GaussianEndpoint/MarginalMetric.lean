import GaussianEndpoint.AffineFisher

/-! Contraction of the Gaussian Fisher metric under a coordinate marginal.
The padded marginal precision D satisfies D S D = D, so the full precision
dominates D. This avoids introducing a probability space of score functions. -/
namespace GaussianEndpoint.Marginal
open Matrix
noncomputable section

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def speedSq (Q : Matrix n n ℝ) (v : n → ℝ) (B : Matrix n n ℝ) : ℝ :=
  v ⬝ᵥ Q *ᵥ v + ((Q * B)^2).trace/2

private theorem trace_nonneg {A B : Matrix n n ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  let U : Matrix n n ℝ := ha.1.eigenvectorUnitary
  have h : A = U * diagonal ha.1.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply,U,Matrix.star_eq_conjTranspose] using ha.1.spectral_theorem
  have pos := hb.conjTranspose_mul_mul_same U
  rw [h, Matrix.mul_assoc, trace_mul_cycle, trace_mul_comm]
  simp only [trace, diag_apply, diagonal_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha.eigenvalues_nonneg i) pos.diag_nonneg

theorem speedSq_le {S D B : Matrix n n ℝ} (hs : S.PosDef)
    (hd : D.IsHermitian) (proj : D*S*D = D) (hb : B.IsHermitian) (v : n → ℝ) :
    speedSq D v B ≤ speedSq S⁻¹ v B := by
  have hD : D.PosSemidef := by
    have h := hs.posSemidef.mul_mul_conjTranspose_same D
    rwa [hd.eq,proj] at h
  have hR : (S⁻¹-D).PosSemidef := by
    have h := hs.inv.posSemidef.mul_mul_conjTranspose_same (1-D*S)
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,hs.isHermitian.eq,hd.eq,
      sub_mul,one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (S.isUnit_iff_isUnit_det.mp hs.isUnit),
      Matrix.mul_one,mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_mul,
      Matrix.nonsing_inv_mul _ (S.isUnit_iff_isUnit_det.mp hs.isUnit),sub_mul,one_mul,proj,sub_self,sub_zero] at h
    exact h
  have mean := hR.dotProduct_mulVec_nonneg v
  simp only [show star v = v by ext; simp, sub_mulVec,dotProduct_sub,sub_nonneg] at mean
  have first := trace_nonneg hR (hs.inv.posSemidef.mul_mul_conjTranspose_same B)
  have second := trace_nonneg hD (hR.mul_mul_conjTranspose_same B)
  simp only [hb.eq,sub_mul,mul_sub,trace_sub,Matrix.mul_assoc] at first second
  unfold speedSq
  simp only [sq, Matrix.mul_assoc]
  linarith

omit [DecidableEq n] [DecidableEq m] in
private theorem trace_block (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- A marginal keeps all velocities of the retained coordinates, even
when the discarded observations are correlated with those coordinates. -/
theorem marginal_le (A Q X : Matrix n n ℝ) (B Y : Matrix n m ℝ) (Z : Matrix m n ℝ)
    (D W : Matrix m m ℝ) (v : n → ℝ) (u : m → ℝ)
    (hs : (fromBlocks A B Bᴴ D).PosDef) (hq : Q.PosDef) (inv : A*Q = 1)
    (hb : (fromBlocks X Y Z W).IsHermitian) :
    speedSq Q v X ≤ speedSq (fromBlocks A B Bᴴ D)⁻¹ (Sum.elim v u) (fromBlocks X Y Z W) := by
  let P := fromBlocks Q (0 : Matrix n m ℝ) 0 (0 : Matrix m m ℝ)
  have hp : P.IsHermitian := by
    unfold P IsHermitian
    rw [fromBlocks_conjTranspose,hq.isHermitian.eq,conjTranspose_zero,conjTranspose_zero,
      conjTranspose_zero]
  have project : P * fromBlocks A B Bᴴ D * P = P := by
    simp [P,fromBlocks_multiply,Matrix.mul_assoc,inv]
  have h := speedSq_le hs hp project hb (Sum.elim v u)
  have id : speedSq P (Sum.elim v u) (fromBlocks X Y Z W) = speedSq Q v X := by
    simp [speedSq,P,sq,fromBlocks_multiply,trace_block,fromBlocks_mulVec,dotProduct,
      Fintype.sum_sum_type,Function.comp_def]
  rwa [id] at h

theorem product_pos {A : Matrix n n ℝ} (ha : A.PosDef) :
    (fromBlocks A (0 : Matrix n m ℝ) 0 (1 : Matrix m m ℝ)).PosDef := by
  let := ha.isUnit.invertible
  have h : (fromBlocks A (0 : Matrix n m ℝ) 0 (1 : Matrix m m ℝ)).PosSemidef := by
    simpa using (PosDef.fromBlocks₁₁ (0 : Matrix n m ℝ) (1 : Matrix m m ℝ) ha).mpr
      (by simpa using (PosSemidef.one : (1 : Matrix m m ℝ).PosSemidef))
  apply h.posDef_iff_isUnit.mpr
  have det := A.isUnit_iff_isUnit_det.mp ha.isUnit
  refine ⟨⟨fromBlocks A 0 0 (1 : Matrix m m ℝ),fromBlocks A⁻¹ 0 0 (1 : Matrix m m ℝ),?_,?_⟩,rfl⟩
  · simp [fromBlocks_multiply, Matrix.mul_nonsing_inv _ det, fromBlocks_one]
  · simp [fromBlocks_multiply, Matrix.nonsing_inv_mul _ det, fromBlocks_one]

theorem product_speed (Q X : Matrix n n ℝ) (v : n → ℝ) :
    speedSq (fromBlocks Q 0 0 (1 : Matrix m m ℝ)) (Sum.elim v 0)
      (fromBlocks X 0 0 0) = speedSq Q v X := by
  simp [speedSq,sq,fromBlocks_multiply,trace_block,fromBlocks_mulVec,dotProduct,
    Fintype.sum_sum_type,Function.comp_def]

end
end GaussianEndpoint.Marginal
