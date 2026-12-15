import GaussianEndpoint.FisherUniqueness

/-! Fixed invertible affine changes of a bivariate observation preserve the
Fisher length of every path and the distance between its endpoints. -/
namespace GaussianEndpoint.AffineFisher
open Matrix HorizontalMetric HorizontalMetric.GaussianCurve FisherDistance
open scoped ENNReal
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev V := Fin 2 → ℝ
abbrev Point := ℝ × ℝ × ℝ × ℝ × ℝ

def mean (x : Point) : V := ![x.1,x.2.1]
def cov (x : Point) : M := sym2 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def point (v : V) (S : M) : Point := (v 0,v 1,S 0 0,S 0 1,S 1 1)
def congruence (A S : M) : M := A*S*Aᵀ
def transform (A : Mˣ) (z : V) (x : Point) : Point :=
  point (z + (A : M)*ᵥmean x) (congruence A (cov x))

private theorem sym2_eq {S : M} (h : Sᵀ = S) : sym2 (S 0 0) (S 0 1) (S 1 1) = S := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact congrFun (congrFun h 1) 0
  · rfl

private theorem sym_cong (A : M) (a b c : ℝ) : (congruence A (sym2 a b c))ᵀ =
    congruence A (sym2 a b c) := by
  simp only [congruence,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rfl

theorem undo (A : Mˣ) (z : V) (x : Point) :
    transform A⁻¹ (-((↑(A⁻¹) : M)*ᵥ z)) (transform A z x) = x := by
  have cv : cov (transform A z x) = congruence A (cov x) := sym2_eq (sym_cong ..)
  have mn : mean (transform A z x) = z+(A:M)*ᵥ mean x := by funext i; fin_cases i <;> rfl
  change point (_ + (↑(A⁻¹) : M)*ᵥ mean (transform A z x))
    (congruence (↑(A⁻¹) : M) (cov (transform A z x))) = x
  rw [mn,cv,Matrix.mulVec_add,Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,
    neg_add_cancel_left]
  have covBack : congruence (↑(A⁻¹) : M) (congruence A (cov x)) = cov x := by
    have tr := congrArg Matrix.transpose A.inv_mul
    simp only [Matrix.transpose_mul, Matrix.transpose_one] at tr
    unfold congruence
    simp only [Matrix.mul_assoc]
    rw [tr, mul_one,← Matrix.mul_assoc,Units.inv_mul,one_mul]
  rw [covBack]
  rfl

theorem redo (A : Mˣ) (z : V) (x : Point) :
    transform A z (transform A⁻¹ (-((↑(A⁻¹) : M)*ᵥ z)) x) = x := by
  simpa only [inv_inv,Matrix.mulVec_neg,neg_neg,Matrix.mulVec_mulVec,Units.mul_inv,
    Matrix.one_mulVec] using undo A⁻¹ (-((↑(A⁻¹) : M)*ᵥ z)) x

private theorem smooth_cong (A : M) {a b c : ℝ → ℝ} (h : ContDiff ℝ 1 a ∧
    ContDiff ℝ 1 b ∧ ContDiff ℝ 1 c) (i j : Fin 2) :
    ContDiff ℝ 1 (fun t => congruence A (sym2 (a t) (b t) (c t)) i j) := by
  obtain ⟨ha,hb,hc⟩ := h
  simp [congruence,Matrix.mul_apply,Fin.sum_univ_succ,sym2]
  fun_prop

def push (A : Mˣ) (z : V) (C : GaussianCurve) : GaussianCurve :=
  let μ := fun t => z+(A:M)*ᵥ ![C.u t,C.v t]
  let S := fun t => congruence A (sym2 (C.a t) (C.b t) (C.c t))
  let Q := fun t => congruence (↑(A⁻¹) : M)ᵀ (sym2 (C.p t) (C.q t) (C.r t))
  {u := fun t => μ t 0, v := fun t => μ t 1, a := fun t => S t 0 0,
   b := fun t => S t 0 1, c := fun t => S t 1 1, p := fun t => Q t 0 0,
   q := fun t => Q t 0 1, r := fun t => Q t 1 1,
   smoothMean := by
     obtain ⟨hu,hv⟩ := C.smoothMean
     constructor <;> simp [μ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> fun_prop
   smoothCov := ⟨smooth_cong _ C.smoothCov _ _,smooth_cong _ C.smoothCov _ _,smooth_cong _ C.smoothCov _ _⟩
   smoothPrec := ⟨smooth_cong _ C.smoothPrec _ _,smooth_cong _ C.smoothPrec _ _,smooth_cong _ C.smoothPrec _ _⟩
   inverse := by
     intro t
     rw [sym2_eq (sym_cong ..) (S := S t),sym2_eq (sym_cong ..) (S := Q t)]
     have tr := congrArg Matrix.transpose A.inv_mul
     simp only [Matrix.transpose_mul,Matrix.transpose_one] at tr
     dsimp [S,Q,congruence]
     simp only [Matrix.mul_assoc]
     rw [← Matrix.mul_assoc (A:M)ᵀ, tr,one_mul,transpose_transpose,
       ← Matrix.mul_assoc (sym2 (C.a t) (C.b t) (C.c t)), C.inverse t,one_mul,Units.mul_inv]
   positive := by
     intro t
     rw [sym2_eq (sym_cong ..) (S := Q t)]
     exact (C.positive t).conjTranspose_mul_mul_same
       (Matrix.mulVec_injective_iff_isUnit.mpr A⁻¹.isUnit) }

theorem push_coordinates (A : Mˣ) (z : V) (C : GaussianCurve) (t : ℝ) :
    (push A z C).coordinates t = transform A z (C.coordinates t) := rfl

private theorem velocity_cong (A : M) {a b c : ℝ → ℝ} {i j k t : ℝ}
    (da : HasDerivAt a i t) (db : HasDerivAt b j t) (dc : HasDerivAt c k t) :
    HasMatrixVelocity (fun s => congruence A (sym2 (a s) (b s) (c s))) (congruence A (sym2 i j k)) t := by
  intro l m
  simpa [congruence,Matrix.mul_apply,Fin.sum_univ_two,sym2] using
    ((((da.const_mul (A l 0)).add (db.const_mul (A l 1))).mul_const (A m 0)).fun_add
    (((db.const_mul (A l 0)).add (dc.const_mul (A l 1))).mul_const (A m 1)))

private theorem fisher_matrix (p q r h z i j k : ℝ) : fisherSpeedSq p q r h z i j k =
    ![h,z] ⬝ᵥ (sym2 p q r *ᵥ ![h,z]) + ((sym2 p q r * sym2 i j k)^2).trace/2 := by
  unfold fisherSpeedSq
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_succ,sym2]
  ring

theorem push_speed (A : Mˣ) (z : V) (C : GaussianCurve) (t : ℝ) :
    (push A z C).fisherSq t = C.fisherSq t := by
  let R := sym2 (C.p t) (C.q t) (C.r t)
  let V' := sym2 (deriv C.a t) (deriv C.b t) (deriv C.c t)
  let v := ![deriv C.u t,deriv C.v t]
  have vel := velocity_cong (A:M) ((C.smoothCov.1.differentiable (by simp) t).hasDerivAt)
    ((C.smoothCov.2.1.differentiable (by simp) t).hasDerivAt)
    ((C.smoothCov.2.2.differentiable (by simp) t).hasDerivAt)
  have hS : sym2 (deriv (push A z C).a t) (deriv (push A z C).b t) (deriv (push A z C).c t) =
      congruence A V' := by
    dsimp only [push]
    rw [(vel 0 0).deriv,(vel 0 1).deriv,(vel 1 1).deriv]
    exact sym2_eq (sym_cong ..)
  have hR : sym2 ((push A z C).p t) ((push A z C).q t) ((push A z C).r t) =
      congruence (↑(A⁻¹):M)ᵀ R := sym2_eq (sym_cong ..)
  have dm (j : Fin 2) : HasDerivAt (fun s => (z + (A:M)*ᵥ ![C.u s,C.v s]) j) (((A:M)*ᵥv) j) t := by
    simp only [Pi.add_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,v,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    exact (((C.smoothMean.1.differentiable (by simp) t).hasDerivAt.const_mul _).add
      ((C.smoothMean.2.differentiable (by simp) t).hasDerivAt.const_mul _)).const_add _
  have hv : ![deriv (push A z C).u t,deriv (push A z C).v t] = (A:M)*ᵥv := by
    ext j; fin_cases j
    · exact (dm 0).deriv
    · exact (dm 1).deriv
  have bil : ((A:M)*ᵥv) ⬝ᵥ (congruence (↑(A⁻¹):M)ᵀ R *ᵥ ((A:M)*ᵥv)) = v ⬝ᵥ (R *ᵥ v) := by
    unfold congruence
    rw [transpose_transpose,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec v, A.inv_mul,
      one_mulVec, dotProduct_transpose_mulVec,mulVec_mulVec, A.inv_mul,one_mulVec,dotProduct_comm]
  have tr := congrArg Matrix.transpose A.inv_mul
  simp only [Matrix.transpose_mul,Matrix.transpose_one] at tr
  have sim : congruence (↑(A⁻¹):M)ᵀ R * congruence A V' = (↑(A⁻¹):M)ᵀ*(R*V')*(A:M)ᵀ := by
    unfold congruence
    simp only [transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑(A⁻¹):M) (A:M),A.inv_mul,one_mul]
  have ts : (((↑(A⁻¹):M)ᵀ*(R*V')*(A:M)ᵀ)^2).trace = ((R*V')^2).trace := by
    let B := (↑(A⁻¹):M)ᵀ
    let T := (A:M)ᵀ
    let X := R*V'
    change ((B*X*T)^2).trace = (X^2).trace
    have h : T*B=1 := tr
    rw [pow_two,pow_two]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T B,h,one_mul,← Matrix.mul_assoc X X,← Matrix.mul_assoc B,
      Matrix.trace_mul_cycle,h,one_mul]
  unfold GaussianCurve.fisherSq
  rw [fisher_matrix,fisher_matrix,hv,hR,hS,bil,sim,ts]

theorem push_length (A : Mˣ) (z : V) (C : GaussianCurve) :
    (push A z C).fisherLength = C.fisherLength :=
  intervalIntegral.integral_congr (fun t _ => congrArg Real.sqrt (push_speed A z C t))

def distance (x y : Point) : ℝ≥0∞ := ⨅ C : GaussianCurve.Between x y, ENNReal.ofReal C.val.fisherLength

/-- A constant-speed minimizing path between any two prescribed endpoints. -/
def Minimizes (x y : Point) (C : GaussianCurve) : Prop :=
  (C.coordinates 0 = x ∧ C.coordinates 1 = y) ∧
    (∀ P : GaussianCurve.Between x y, C.fisherLength ≤ P.val.fisherLength) ∧
    ∀ s ∈ Set.Icc 0 1, Real.sqrt (C.fisherSq s) = C.fisherLength

theorem distance_transform (A : Mˣ) (z : V) (x y : Point) :
    distance (transform A z x) (transform A z y) = distance x y := by
  let back := fun C => push A⁻¹ (-((↑(A⁻¹) : M)*ᵥ z)) C
  apply le_antisymm <;> apply le_iInf <;> intro C
  · let P : GaussianCurve.Between (transform A z x) (transform A z y) :=
      ⟨push A z C.val,congrArg (transform A z) C.property.1,congrArg (transform A z) C.property.2⟩
    exact (iInf_le (fun Q : GaussianCurve.Between _ _ => ENNReal.ofReal Q.val.fisherLength) P).trans
      (le_of_eq (congrArg ENNReal.ofReal (push_length A z C.val)))
  · let P : GaussianCurve.Between x y := ⟨back C.val,by
      rw [show (back C.val).coordinates 0 = _ from push_coordinates .., C.property.1,undo],by
      rw [show (back C.val).coordinates 1 = _ from push_coordinates .., C.property.2,undo]⟩
    exact (iInf_le (fun Q : GaussianCurve.Between x y => ENNReal.ofReal Q.val.fisherLength) P).trans
      (le_of_eq (congrArg ENNReal.ofReal (push_length ..)))

theorem push_minimizes {x y : Point} {C : GaussianCurve} (h : Minimizes x y C) (A : Mˣ) (z : V) :
    Minimizes (transform A z x) (transform A z y) (push A z C) := by
  obtain ⟨ends,hmin,hspeed⟩ := h
  refine ⟨⟨congrArg (transform A z) ends.1,congrArg (transform A z) ends.2⟩,?_,?_⟩
  · intro P
    let C' := push A⁻¹ (-((↑(A⁻¹):M)*ᵥz)) P.val
    let Q : GaussianCurve.Between x y := ⟨C',by
      rw [show C'.coordinates 0 = _ from push_coordinates ..,P.property.1,undo],by
      rw [show C'.coordinates 1 = _ from push_coordinates ..,P.property.2,undo]⟩
    have hl : Q.val.fisherLength = P.val.fisherLength := push_length ..
    rw [push_length,← hl]
    exact hmin Q
  · intro s hs
    rw [push_speed,push_length]; exact hspeed s hs

theorem pull_minimizes {x y : Point} (A : Mˣ) (z : V) {C : GaussianCurve}
    (h : Minimizes (transform A z x) (transform A z y) C) :
    Minimizes x y (push A⁻¹ (-((↑(A⁻¹):M)*ᵥ z)) C) := by
  simpa only [undo] using push_minimizes h A⁻¹ (-((↑(A⁻¹):M)*ᵥ z))

end
end GaussianEndpoint.AffineFisher
