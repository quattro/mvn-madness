import GaussianEndpoint.SPDDistance

/-! Global smooth Gaussian coordinates for the exchange-self-dual SPD cone. -/
namespace GaussianEndpoint.SelfDualChart
open Matrix HorizontalMetric
noncomputable section
abbrev M := SPDDistance.M

def detP (G : M) := G 0 0 * G 1 1 - G 0 1 ^ 2
def covA (G : M) := G 1 1 / detP G
def covB (G : M) := -(G 0 1) / detP G
def covC (G : M) := G 0 0 / detP G
def meanU (G : M) := covA G * G 2 0 + covB G * G 2 1
def meanV (G : M) := covB G * G 2 0 + covC G * G 2 1
def skew (G : M) := (G 3 1 + meanU G * G 2 1 - meanU G ^ 2 * G 0 1 / 2) / G 1 1 -
  meanU G * meanV G / 2

theorem precision_pos {G : M} (hp : G.PosDef) : (sym2 (G 0 0) (G 0 1) (G 1 1)).PosDef := by
  let e : Fin 2 → Fin 5 := fun i => i.castLE (by decide)
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)
  have h := hp.submatrix he
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hp.isHermitian.apply 1 0)

theorem detP_pos {G : M} (hp : G.PosDef) : 0 < detP G := by
  simpa [detP, sym2, Matrix.det_fin_two, sq] using (precision_pos hp).det_pos

theorem covariance_inverse {G : M} (hp : G.PosDef) :
    sym2 (covA G) (covB G) (covC G) * sym2 (G 0 0) (G 0 1) (G 1 1) = 1 := by
  have hd := (detP_pos hp).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2, covA, covB, covC, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> unfold detP <;> ring

private def reduced (p q r d f g s j k a b c : ℝ) : M :=
  !![p,q,0,d,f; q,r,0,0,g; 0,0,s,j,k; d,0,j,a,b; f,g,k,b,c]

local macro "entry5" : tactic => `(tactic|
  simp [exchange, reduced, liftFactor, liftBlocks, Matrix.mul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fin.sum_univ_succ])

private theorem reduced_eq {p q r d f g s j k a b c : ℝ}
    (hr : r ≠ 0) (hs : 0 < s) (hd : p*r-q^2 ≠ 0)
    (hJ : let X := reduced p q r d f g s j k a b c; X*exchange*X = exchange) :
    reduced p q r d f g s j k a b c = liftBlocks p q r (r/(p*r-q^2)) (-q/(p*r-q^2)) (p/(p*r-q^2)) := by
  dsimp only at hJ
  have E (i l : Fin 5) := congrFun (congrFun hJ i) l
  have e00 := E 0 0
  have e11 := E 1 1
  have e01 := E 0 1
  have e02 := E 0 2
  have e12 := E 1 2
  have e22 := E 2 2
  have e03 := E 0 3
  have e04 := E 0 4
  have e13 := E 1 3
  have e14 := E 1 4
  clear E hJ
  simp [exchange, reduced, Matrix.mul_apply, Fin.sum_univ_succ] at *
  have hg : g = 0 := by grobner
  subst g
  have hf : f=0 := by grobner
  subst f
  have hh : d=0 := by grobner
  subst d
  have hj : j=0 := by grobner
  subst j
  have hk : k=0 := by grobner
  subst k
  have hs1 : s=1 := by nlinarith [e22]
  subst s
  have ha : a = r/(p*r-q^2) := (eq_div_iff hd).mpr (by grobner)
  have hb : b = -q/(p*r-q^2) := (eq_div_iff hd).mpr (by grobner)
  have hc : c = p/(p*r-q^2) := (eq_div_iff hd).mpr (by grobner)
  subst a b c
  rfl

private theorem factor_inverse (u v w : ℝ) :
    liftFactor (-u) (-v) (-w) * liftFactor u v w = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> entry5 <;> ring

private theorem factor_exchange (u v w : ℝ) :
    (liftFactor u v w).transpose * exchange * liftFactor u v w = exchange ∧
    liftFactor u v w * exchange * (liftFactor u v w).transpose = exchange := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> entry5 <;> ring

private theorem reduced_form (T : M) {p q r : ℝ} (hs : ∀ i j, T i j = T j i)
    (h00 : T 0 0 = p) (h01 : T 0 1 = q) (h11 : T 1 1 = r)
    (h20 : T 2 0 = 0) (h21 : T 2 1 = 0) (h31 : T 3 1 = 0) :
    T = reduced p q r (T 3 0) (T 4 0) (T 4 1) (T 2 2) (T 3 2) (T 4 2)
      (T 3 3) (T 4 3) (T 4 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reduced] <;>
    first | assumption | exact hs .. | exact (hs ..).trans h20 | exact (hs ..).trans h21 |
      exact (hs ..).trans h31 | exact (hs ..).trans h01

/-- Recover all Gaussian and skew coordinates of any self-dual SPD matrix. -/
theorem reconstruct {G : M} (hp : G.PosDef) (hJ : G*exchange*G = exchange) :
    lift (G 0 0) (G 0 1) (G 1 1) (covA G) (covB G) (covC G) (meanU G) (meanV G) (skew G) = G := by
  let u := meanU G
  let v := meanV G
  let w := skew G
  let K := liftFactor (-u) (-v) (-w)
  let L := liftFactor u v w
  let T := K*G*K.transpose
  have hK : K*L = 1 := factor_inverse ..
  have hL : L*K = 1 := mul_eq_one_comm.mp hK
  have hT : T.PosDef := hp.mul_mul_conjTranspose_same <|
    Matrix.vecMul_injective_of_isUnit (⟨⟨K, L, hK, hL⟩, rfl⟩)
  have hTT : T*exchange*T = exchange := by
    change (K*G*K.transpose)*exchange*(K*G*K.transpose)=exchange
    calc
      _ = K*(G*(K.transpose*exchange*K)*G)*K.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(factor_exchange ..).1, hJ, (factor_exchange ..).2]
  have hs (i j : Fin 5) : T i j = T j i := (hT.isHermitian.apply i j).symm
  have h10 : G 1 0 = G 0 1 := hp.isHermitian.apply 0 1
  have hd := (detP_pos hp).ne'
  have hr : G 1 1 ≠ 0 := hp.diag_pos.ne'
  have h20 : T 2 0 = 0 := by
    simp only [T, K, Matrix.mul_apply, Matrix.transpose_apply]
    simp [liftFactor, Fin.sum_univ_succ,
      u, v, meanU, meanV, covA, covB, covC, h10]
    field_simp
    unfold detP
    ring
  have h21 : T 2 1 = 0 := by
    simp only [T, K, Matrix.mul_apply, Matrix.transpose_apply]
    simp [liftFactor, Fin.sum_univ_succ,
      u, v, meanU, meanV, covA, covB, covC]
    field_simp
    unfold detP
    ring
  have h31 : T 3 1 = 0 := by
    simp only [T, K, Matrix.mul_apply, Matrix.transpose_apply]
    simp [liftFactor, Fin.sum_univ_succ,
      w, skew, ← show u = meanU G from rfl, ← show v = meanV G from rfl]
    field_simp
    ring
  have h00 : T 0 0 = G 0 0 := by
    simp only [T, K, Matrix.mul_apply, Matrix.transpose_apply]
    simp [liftFactor, Fin.sum_univ_succ]
  have h01 : T 0 1 = G 0 1 := by
    simp only [T, K, Matrix.mul_apply, Matrix.transpose_apply]
    simp [liftFactor, Fin.sum_univ_succ]
  have h11 : T 1 1 = G 1 1 := by
    simp only [T, K, Matrix.mul_apply, Matrix.transpose_apply]
    simp [liftFactor, Fin.sum_univ_succ]
  let R := reduced (G 0 0) (G 0 1) (G 1 1) (T 3 0) (T 4 0) (T 4 1) (T 2 2) (T 3 2)
    (T 4 2) (T 3 3) (T 4 3) (T 4 4)
  have hR : T = R := reduced_form T hs h00 h01 h11 h20 h21 h31
  rw [hR] at hTT
  have hblocks : T = liftBlocks (G 0 0) (G 0 1) (G 1 1) (covA G) (covB G) (covC G) :=
    hR.trans (reduced_eq hr (hT.diag_pos (i := 2)) hd hTT)
  change L*_ * L.transpose = G
  rw [← hblocks]
  change L*(K*G*K.transpose)*L.transpose = G
  calc
    _ = (L*K)*G*(L*K).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = G := by rw [hL, Matrix.transpose_one, one_mul, mul_one]

private theorem smooth_cov {A : ℝ → M} (ha : SPDDistance.Smooth A) (hp : ∀ t, (A t).PosDef) :
    ContDiff ℝ 1 (fun t => covA (A t)) ∧ ContDiff ℝ 1 (fun t => covB (A t)) ∧
    ContDiff ℝ 1 (fun t => covC (A t)) := by
  have hd : ContDiff ℝ 1 (fun t => detP (A t)) := ((ha 0 0).mul (ha 1 1)).sub ((ha 0 1).pow 2)
  have hin (t : ℝ) := (detP_pos (hp t)).ne'
  exact ⟨(ha 1 1).div hd hin, (ha 0 1).neg.div hd hin, (ha 0 0).div hd hin⟩

private theorem smooth_mean {A : ℝ → M} (ha : SPDDistance.Smooth A) (hp : ∀ t, (A t).PosDef) :
    ContDiff ℝ 1 (fun t => meanU (A t)) ∧ ContDiff ℝ 1 (fun t => meanV (A t)) := by
  obtain ⟨a,b,c⟩ := smooth_cov ha hp
  exact ⟨(a.mul (ha 2 0)).add (b.mul (ha 2 1)), (b.mul (ha 2 0)).add (c.mul (ha 2 1))⟩

theorem skew_smooth {A : ℝ → M} (ha : SPDDistance.Smooth A) (hp : ∀ t, (A t).PosDef) :
    ContDiff ℝ 1 (fun t => skew (A t)) := by
  obtain ⟨hu,hv⟩ := smooth_mean ha hp
  have hn := ((ha 3 1).add (hu.mul (ha 2 1))).sub (((hu.pow 2).mul (ha 0 1)).div_const 2)
  exact (hn.div (ha 1 1) (fun t => (hp t).diag_pos.ne')).sub ((hu.mul hv).div_const 2)

/-- Smooth projection by the global block Cholesky coordinates. -/
def project (A : ℝ → M) (ha : SPDDistance.Smooth A) (hp : ∀ t, (A t).PosDef) : GaussianCurve where
  u t := meanU (A t)
  v t := meanV (A t)
  a t := covA (A t)
  b t := covB (A t)
  c t := covC (A t)
  p t := A t 0 0
  q t := A t 0 1
  r t := A t 1 1
  smoothMean := smooth_mean ha hp
  smoothCov := smooth_cov ha hp
  smoothPrec := ⟨ha 0 0, ha 0 1, ha 1 1⟩
  inverse t := covariance_inverse (hp t)
  positive t := precision_pos (hp t)

theorem project_lift {A : ℝ → M} (ha : SPDDistance.Smooth A) (hp : ∀ t, (A t).PosDef)
    (hJ : ∀ t, A t * exchange * A t = exchange) :
    (project A ha hp).matrixLift (fun t => skew (A t)) = A :=
  funext fun t => reconstruct (hp t) (hJ t)

/-- The projection recovers the supplied Gaussian and skew coordinates. -/
theorem coordinates_lift {p q r a b c : ℝ} (hp : (sym2 p q r).PosDef)
    (hi : sym2 a b c * sym2 p q r = 1) (u v w : ℝ) :
    let G := lift p q r a b c u v w
    (meanU G, meanV G, covA G, covB G, covC G, skew G) = (u,v,a,b,c,w) := by
  let G := lift p q r a b c u v w
  have hP : G 0 0 = p ∧ G 0 1 = q ∧ G 1 1 = r ∧ G 2 0 = u*p+v*q ∧
      G 2 1 = u*q+v*r ∧ G 3 1 = (-u^2/2)*q+(w-u*v/2)*r := by
    simp only [G, lift, Matrix.mul_apply, Matrix.transpose_apply]
    simp [liftFactor, liftBlocks, Fin.sum_univ_succ]
  obtain ⟨h00,h01,h11,h20,h21,h31⟩ := hP
  have hd : p*r-q^2 ≠ 0 := by simpa [sym2, Matrix.det_fin_two,sq] using hp.det_pos.ne'
  have hr : r ≠ 0 := hp.diag_pos (i := 1) |>.ne'
  have E (i j : Fin 2) := congrFun (congrFun hi i) j
  have e00 := E 0 0
  have e01 := E 0 1
  have e10 := E 1 0
  have e11 := E 1 1
  simp [sym2, Matrix.mul_apply, Fin.sum_univ_succ] at e00 e01 e10 e11
  have hcov : covA G = a ∧ covB G = b ∧ covC G = c := by
    simp only [covA, covB, covC, detP, h00, h01, h11, div_eq_iff hd]
    exact ⟨by grobner, by grobner, by grobner⟩
  obtain ⟨ha,hb,hc⟩ := hcov
  have hu : meanU G = u := by simp only [meanU, ha, hb, h20, h21]; grobner
  have hv : meanV G = v := by simp only [meanV, hb, hc, h20, h21]; grobner
  have hw : skew G = w := by
    simp only [skew, hu, hv, h31, h01, h11, h21]
    field_simp
    ring
  change (meanU G, meanV G, covA G, covB G, covC G, skew G) = _
  rw [hu,hv,ha,hb,hc,hw]

end
end GaussianEndpoint.SelfDualChart
