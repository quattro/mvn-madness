import GaussianEndpoint.SPDDistance

/-! Equality in the affine-invariant distance inequality for paths of constant
speed. The argument allows eigenvalue multiplicities. -/
namespace GaussianEndpoint.SPDDistance
open Matrix MeasureTheory
open scoped Topology Interval
noncomputable section

private theorem constant_velocity {f : ℝ → Fin 5 → ℝ} (hf : ∀ i, ContDiff ℝ 1 (fun t => f t i))
    (d : Fin 5 → ℝ) (h0 : ∀ i, f 0 i = 0) (h1 : ∀ i, f 1 i = d i)
    (bound : ∀ t ∈ Set.Icc 0 1, (∑ i, (deriv (fun s => f s i) t)^2) ≤ ∑ i, (d i)^2) :
    ∀ t ∈ Set.Icc 0 1, ∀ i, deriv (fun s => f s i) t = d i := by
  let df (t : ℝ) (i : Fin 5) := deriv (fun s => f s i) t
  let P (t : ℝ) := ∑ i, d i*df t i
  let N := ∑ i, (d i)^2
  have hsq (t : ℝ) : (∑ i, (df t i-d i)^2) = (∑ i, (df t i)^2) - 2*P t + N := by
    simp only [P,N,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle (t : ℝ) (ht : t ∈ Set.Icc 0 1) : P t ≤ N := by
    have hb : (∑ i, (df t i)^2) ≤ N := bound t ht
    linarith [hsq t,Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin 5) _ => sq_nonneg (df t i-d i))]
  have hP : Continuous P := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).continuous_deriv_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => d i*f s i)
      (fun i _ => ((hf i).differentiable (by simp) t).hasDerivAt.const_mul (d i))) (hP.intervalIntegrable _ _)
  have hInt : (∫ t in (0:ℝ)..1,P t) = N := by
    simpa only [h0,h1,mul_zero,Finset.sum_const_zero,sub_zero,← sq,N] using hFTC
  intro t ht i
  have heq : P t = N := by
    apply (hle t ht).antisymm
    by_contra! hh
    have bad := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (0:ℝ)) (b := 1) (g := fun _ => N) (by norm_num)
      hP.continuousOn continuousOn_const (fun s hs => hle s ⟨hs.1.le,hs.2⟩) ⟨t,ht,hh⟩
    simp [hInt] at bad
  have hb : (∑ i, (df t i)^2) ≤ N := bound t ht
  have hi := Finset.single_le_sum (s := Finset.univ) (fun (j : Fin 5) _ => sq_nonneg (df t j-d j)) (Finset.mem_univ i)
  change df t i = d i
  nlinarith [hsq t,sq_nonneg (df t i-d i)]

private theorem triangular_eq_diagonal {W : M} (htri : W.IsLowerTriangular)
    (h : (∑ i, ∑ j, (W i j+W j i)^2) = 4*∑ i, (W i i)^2) :
    W = Matrix.diagonal (fun i => W i i) := by
  let row (i : Fin 5) := ∑ j ∈ Finset.univ.erase i, (W i j+W j i)^2
  have hrow (i : Fin 5) : (∑ j, (W i j+W j i)^2) = row i + 4*(W i i)^2 := by
    have he := Finset.sum_erase_add (s := Finset.univ) (f := fun j => (W i j+W j i)^2) (Finset.mem_univ i)
    change _ = (∑ j ∈ Finset.univ.erase i, (W i j+W j i)^2) + _
    rw [← he]
    ring
  simp only [hrow,Finset.sum_add_distrib, ← Finset.mul_sum,add_eq_right] at h
  have hr : ∀ i, row i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (W i j+W j i)))).1 h i (Finset.mem_univ i)
  ext i j
  by_cases hij : i=j
  · subst j; simp
  rw [Matrix.diagonal_apply_ne _ hij]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact htri hlt
  · have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (W i j+W j i))).1
        (hr i) j (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩)
    rw [htri hgt,add_zero] at hj
    exact (sq_eq_zero_iff).1 hj

/-- A constant-speed path from the identity to a positive diagonal matrix at
the sharp speed bound follows its diagonal real powers. -/
theorem diagonal_rigidity {A : ℝ → M} (ha : Smooth A) (hp : ∀ t, (A t).PosDef)
    {v : Fin 5 → ℝ} (hv : ∀ i, 0 < v i) (h0 : A 0 = 1) (h1 : A 1 = Matrix.diagonal v)
    (speed : ∀ t ∈ Set.Icc 0 1, Real.sqrt (speedSq A t) =
      Real.sqrt (∑ i, (Real.log (v i)/2)^2)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    A t = Matrix.diagonal (fun i => Real.exp (t * Real.log (v i))) := by
  let d (i : Fin 5) := Real.log (v i)/2
  let L (s : ℝ) := Cholesky.factor (A s)
  let f (s : ℝ) (i : Fin 5) := Real.log (L s i i)
  have hl : Smooth L := Cholesky.factor_smooth ha hp
  have hf (i : Fin 5) : ContDiff ℝ 1 (fun s => f s i) :=
    (hl i i).log fun s => ((Cholesky.factor_spec (A s) (hp s)).2.1 i).ne'
  have hStart : L 0 = 1 := by
    simp [L,h0,← Matrix.diagonal_one,Cholesky.factor_diagonal]
  have hf0 (i : Fin 5) : f 0 i = 0 := by simp [f,hStart]
  have hf1 (i : Fin 5) : f 1 i = d i := by
    simp [f,L,d,h1,Cholesky.factor_diagonal,Real.log_sqrt (hv i).le]
  have speed' (s : ℝ) (hs : s ∈ Set.Icc 0 1) : speedSq A s = ∑ i, (d i)^2 := by
    have pos := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (chol_speed_bound ha hp s)
    rw [← Real.sq_sqrt pos, speed s hs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have vel := constant_velocity hf d hf0 hf1 (fun s hs => (chol_speed_bound ha hp s).trans_eq (speed' s hs))
  have ode (s : ℝ) (hs : s ∈ Set.Icc 0 1) (i j : Fin 5) :
      deriv (fun x => L x i j) s = L s i j * d j := by
    let W := cholBody A s
    obtain ⟨hw,hd,hdiag,hSq⟩ := chol_body_spec ha hp s
    have hdiag' (k : Fin 5) : W k k = d k := (hdiag k).trans (vel s hs k)
    have heq : W = Matrix.diagonal d := by
      calc
        _ = Matrix.diagonal (fun k => W k k) := triangular_eq_diagonal hw (by
          rw [← hSq,speed' s hs]
          simp only [hdiag'])
        _ = _ := congrArg Matrix.diagonal (funext hdiag')
    change velocity L s = L s * W at hd
    rw [heq] at hd
    exact (congrFun (congrFun hd i) j).trans (Matrix.mul_diagonal ..)
  have factor_t : L t = Matrix.diagonal (fun i => Real.exp (t*d i)) := by
    ext i j
    have hprod (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
        HasDerivAt (fun x => L x i j * Real.exp (-(x*d j))) 0 s := by
      have hL := ((hl i j).differentiable (by simp) s).hasDerivAt
      rw [ode s hs i j] at hL
      have he : HasDerivAt (fun x : ℝ => Real.exp (-(x*d j)))
          (-(d j)*Real.exp (-(s*d j))) s := by
        convert (((hasDerivAt_id s).mul_const (d j)).neg.exp) using 1 <;> simp [mul_comm]
      convert hL.mul he using 1; ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (fun s hs => hprod s (by
        rw [Set.uIcc_of_le ht.1] at hs
        exact ⟨hs.1,hs.2.trans ht.2⟩)) (intervalIntegrable_const (μ := volume))
    simp only [intervalIntegral.integral_zero,zero_mul,neg_zero,Real.exp_zero,mul_one, hStart] at hFTC
    have hv' : L t i j * Real.exp (-(t*d j)) = (1:M) i j := (sub_eq_zero.mp hFTC.symm)
    rw [Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne'] at hv'
    rw [hv']
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  rw [← (Cholesky.factor_spec (A t) (hp t)).2.2]
  change L t * (L t).transpose = _
  rw [factor_t,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  simp only [← Real.exp_add]
  congr 1
  dsimp [d]
  ring

/-- Equality for an arbitrary SPD endpoint follows by rotating the candidate
and the real power curve into the same eigenbasis. -/
theorem identity_minimizer_unique {A : ℝ → M} (ha : Smooth A) (hp : ∀ t, (A t).PosDef)
    (h0 : A 0 = 1) (speed : ∀ t ∈ Set.Icc 0 1, Real.sqrt (speedSq A t) = radius (A 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : A t = powerPath (A 1) t := by
  let G := A 1
  let h := (hp 1).isHermitian
  let Q := star h.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ M Q
  have hG : φ G = Matrix.diagonal h.eigenvalues := by
    simpa only [φ,Q,RCLike.ofReal_real_eq_id,Function.id_comp] using h.conjStarAlgAut_star_eigenvectorUnitary
  have rigid (B : ℝ → M) (hb : Smooth B) (hbpos : ∀ s, (B s).PosDef) (hb0 : B 0 = 1)
      (hb1 : B 1 = G) (hsp : ∀ s ∈ Set.Icc 0 1, Real.sqrt (speedSq B s) = radius G) :
      φ (B t) = Matrix.diagonal (fun i => Real.exp (t*Real.log (h.eigenvalues i))) := by
    apply diagonal_rigidity (A := rotate Q B) (rotate_smooth Q hb) (rotate_pos Q hbpos)
      (hp 1).eigenvalues_pos (by simp [rotate,hb0]) (by change φ (B 1) = _; rw [hb1,hG]) _ ht
    intro s hs
    rw [rotate_speed Q hb hbpos,hsp s hs,radius_eq (hp 1)]
  obtain ⟨hsm,hpp,hp0,hp1,hspd,_,_⟩ := powerPath_minimizes (hp 1)
  exact φ.injective ((rigid A ha hp h0 rfl speed).trans (rigid _ hsm hpp hp0 hp1 (fun s _ => hspd s)).symm)


theorem powerPath_half_sq {G : M} (hp : G.PosDef) : (powerPath G (1/2))^2 = G := by
  change cfc (fun r : ℝ => r^(1/2:ℝ)) G ^ 2 = G
  simp_rw [← Real.sqrt_eq_rpow]
  rw [← cfc_pow Real.sqrt 2 G Real.continuous_sqrt.continuousOn hp.isHermitian.isSelfAdjoint]
  calc
    _ = cfc id G := by
      apply cfc_congr
      intro r hr
      obtain ⟨i,rfl⟩ := hp.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hr
      exact Real.sq_sqrt (hp.eigenvalues_pos i).le
    _ = G := cfc_id ℝ G hp.isHermitian.isSelfAdjoint

end
end GaussianEndpoint.SPDDistance
