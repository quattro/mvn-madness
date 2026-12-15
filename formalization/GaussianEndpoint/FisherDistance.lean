import GaussianEndpoint.SelfDualChart

/-! Fisher length and distance for standardized bivariate Gaussian endpoints. -/

namespace GaussianEndpoint.FisherDistance

open Matrix HorizontalMetric HorizontalMetric.GaussianCurve
open scoped Topology ENNReal
noncomputable section

abbrev source : ℝ × ℝ × ℝ × ℝ × ℝ := (0,0,1,0,1)
abbrev target (a b u v : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ := (u,v,a,0,b)

/-- Infimum of Fisher lengths of all C¹ Gaussian curves joining the standard
normal law to the normal law with mean (u,v) and covariance diag(a,b). -/
def distance (a b u v : ℝ) : ℝ≥0∞ :=
  ⨅ C : Between source (target a b u v), ENNReal.ofReal C.val.fisherLength

private theorem blocks_pos {p q r a b c : ℝ}
    (hp : (sym2 p q r).PosDef) (hc : (sym2 a b c).PosDef) :
    (liftBlocks p q r a b c).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro x hx
  let y : Fin 2 → ℝ := ![x 0,x 1]
  let z : Fin 2 → ℝ := ![x 3,x 4]
  have he : star x ⬝ᵥ (liftBlocks p q r a b c *ᵥ x) =
      star y ⬝ᵥ (sym2 p q r *ᵥ y) + (x 2)^2 + star z ⬝ᵥ (sym2 a b c *ᵥ z) := by
    simp [liftBlocks,sym2,y,z,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  rw [he]
  have hy := hp.posSemidef.dotProduct_mulVec_nonneg y
  have hz := hc.posSemidef.dotProduct_mulVec_nonneg z
  by_cases ey : y = 0
  · by_cases ez : z = 0
    · have ex : x 2 ≠ 0 := by
        intro h
        apply hx
        funext i
        fin_cases i
        · exact congrFun ey 0
        · exact congrFun ey 1
        · exact h
        · exact congrFun ez 0
        · exact congrFun ez 1
      linarith [sq_pos_of_ne_zero ex]
    · linarith [hc.dotProduct_mulVec_pos ez, sq_nonneg (x 2)]
  · linarith [hp.dotProduct_mulVec_pos ey, sq_nonneg (x 2)]

theorem matrixLift_posDef (C : GaussianCurve) (w : ℝ → ℝ) (s : ℝ) :
    (C.matrixLift w s).PosDef := by
  have hc := (C.positive s).inv
  rw [Matrix.inv_eq_left_inv (C.inverse s)] at hc
  have hinv (u v k : ℝ) : liftFactor u v k * liftFactor (-u) (-v) (-k) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [liftFactor,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  have hinj : Function.Injective (liftFactor (C.u s) (C.v s) (w s)).vecMul := by
    intro x y h
    have hh := congrArg (fun z => (liftFactor (-(C.u s)) (-(C.v s)) (-(w s))).vecMul z) h
    simpa only [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one] using hh
  exact (blocks_pos (C.positive s) hc).mul_mul_conjTranspose_same hinj

theorem matrixLift_smooth (C : GaussianCurve) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    ∀ i j, ContDiff ℝ 1 (fun t => C.matrixLift w t i j) := by
  have smul {A B : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
      (ha : ∀ i j, ContDiff ℝ 1 (fun t => A t i j))
      (hb : ∀ i j, ContDiff ℝ 1 (fun t => B t i j)) :
      ∀ i j, ContDiff ℝ 1 (fun t => (A t * B t) i j) := by
    intro i j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum (fun k _ => (ha i k).mul (hb k j))
  obtain ⟨hu,hv⟩ := C.smoothMean
  obtain ⟨ha,hb,hc⟩ := C.smoothCov
  obtain ⟨hp,hq,hr⟩ := C.smoothPrec
  have hL : ∀ i j, ContDiff ℝ 1 (fun t => liftFactor (C.u t) (C.v t) (w t) i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [liftFactor] <;> fun_prop
  have hD : ∀ i j, ContDiff ℝ 1 (fun t => liftBlocks (C.p t) (C.q t) (C.r t)
      (C.a t) (C.b t) (C.c t) i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [liftBlocks] <;> fun_prop
  exact smul (smul hL hD) (fun i j => hL j i)

theorem matrixLift_at_target (C : GaussianCurve) {a b u v s : ℝ}
    (h : C.coordinates s = target a b u v) (ha : 0 < a) (hb : 0 < b) (w : ℝ → ℝ) :
    C.matrixLift w s = diagonalLift a b u v (w s) := by
  obtain ⟨hu,hv,hA,hB,hC⟩ : C.u s = u ∧ C.v s = v ∧ C.a s = a ∧ C.b s = 0 ∧ C.c s = b := by
    simpa [coordinates,target] using h
  have hinv := C.inverse s
  rw [hA,hB,hC] at hinv
  have hd : sym2 a 0 b * sym2 a⁻¹ 0 b⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2,Matrix.mul_apply,Fin.sum_univ_succ,ha.ne',hb.ne']
  have he := Matrix.right_inv_eq_right_inv hinv hd
  unfold matrixLift diagonalLift
  rw [hu,hv,hA,hB,hC,show C.p s = a⁻¹ from congrFun (congrFun he 0) 0,
      show C.q s = 0 from congrFun (congrFun he 0) 1, show C.r s = b⁻¹ from congrFun (congrFun he 1) 1]

theorem diagonalLift_source : diagonalLift (1:ℝ) 1 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalLift,lift,liftFactor,liftBlocks,Matrix.transpose_apply,Matrix.mul_apply,
      Matrix.one_apply,Fin.sum_univ_succ]

/-- Every Gaussian competitor has a horizontal lift ending in the target
fiber, so its length dominates the log radius of that representative. -/
theorem competitor_bound {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (C : Between source (target a b u v)) :
    ∃ w : ℝ, SPDDistance.radius (diagonalLift a b u v w) ≤ C.val.fisherLength := by
  let w := C.val.horizontalGauge 0 0
  have hw : w 0 = 0 := C.val.horizontalGauge_initial 0 0
  have h0 : C.val.matrixLift w 0 = 1 := by
    rw [matrixLift_at_target C.val (a := 1) (b := 1) (u := 0) (v := 0) C.property.1
      (by norm_num) (by norm_num),hw,diagonalLift_source]
  have hp := SPDDistance.identity_distance_lower_bound
    (matrixLift_smooth C.val (C.val.horizontalGauge_contDiff 0 0))
    (matrixLift_posDef C.val w) h0
  rw [matrixLift_at_target C.val C.property.2 ha hb] at hp
  exact ⟨w 1,hp.trans_eq (C.val.horizontalGauge_preserves_length 0 0)⟩


private theorem chart_diagonal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v w : ℝ) :
    let G := diagonalLift a b u v w
    (SelfDualChart.meanU G,SelfDualChart.meanV G,SelfDualChart.covA G,
      SelfDualChart.covB G,SelfDualChart.covC G,SelfDualChart.skew G) = (u,v,a,0,b,w) := by
  have hd : sym2 a⁻¹ 0 b⁻¹ = Matrix.diagonal ![a⁻¹,b⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hP : (sym2 a⁻¹ 0 b⁻¹).PosDef := by
    rw [hd,Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp [ha,hb]
  have hi : sym2 a 0 b * sym2 a⁻¹ 0 b⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2,Matrix.mul_apply,Fin.sum_univ_succ,ha.ne',hb.ne']
  exact SelfDualChart.coordinates_lift hP hi u v w

/-- Project the real power segment of any lift. Its Fisher length is bounded
by the log radius, and lifting it using the chart recovers each matrix power. -/
theorem projected_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v w : ℝ) :
    ∃ (C : Between source (target a b u v)) (z : GaugeFrom 0),
      C.val.matrixLift z.val = SPDDistance.powerPath (diagonalLift a b u v w) ∧
      z.val 1 = w ∧ C.val.fisherLength ≤ SPDDistance.radius (diagonalLift a b u v w) := by
  let G := diagonalLift a b u v w
  have hG := diagonalLift_posDef a b u v w ha hb
  obtain ⟨hs,hp,h0,h1,_,hL,_⟩ := SPDDistance.powerPath_minimizes hG
  let A := SPDDistance.powerPath G
  let C := SelfDualChart.project A hs hp
  let z := fun t => SelfDualChart.skew (A t)
  have hz : ContDiff ℝ 1 z := SelfDualChart.skew_smooth hs hp
  have recon : C.matrixLift z = A := SelfDualChart.project_lift hs hp
    (SPDDistance.powerPath_preserves hG (diagonalLift_preserves_exchange a b u v w ha.ne' hb.ne'))
  have coord (s : ℝ) {a' b' u' v' k : ℝ} (h : A s = diagonalLift a' b' u' v' k)
      (hA : 0 < a') (hB : 0 < b') :
      C.coordinates s = target a' b' u' v' ∧ z s = k := by
    have he := chart_diagonal hA hB u' v' k
    change (SelfDualChart.meanU _,SelfDualChart.meanV _,SelfDualChart.covA _,
      SelfDualChart.covB _,SelfDualChart.covC _,SelfDualChart.skew _) = _ at he
    rw [← h] at he
    simp only [Prod.mk.injEq] at he
    exact ⟨by simp only [coordinates,target,Prod.mk.injEq]; exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1⟩,
      he.2.2.2.2.2⟩
  have init := coord 0 (h0.trans diagonalLift_source.symm) (by norm_num) (by norm_num)
  have fin := coord 1 h1 ha hb
  refine ⟨⟨C,init.1,fin.1⟩,⟨z,hz,init.2⟩,recon,fin.2,?_⟩
  have hf := C.fisherLength_le_liftedLength hz
  change C.fisherLength ≤ SPDDistance.length (C.matrixLift z) at hf
  rw [recon] at hf
  exact hf.trans_eq hL

/-- The Fisher distance equals the infimum of the log radii over the entire
fiber of a positive diagonal target. -/
theorem distance_eq_fiber {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    distance a b u v = ⨅ w : ℝ, ENNReal.ofReal (SPDDistance.radius (diagonalLift a b u v w)) := by
  apply le_antisymm
  · apply le_iInf
    intro w
    obtain ⟨C,_,_,_,hf⟩ := projected_power ha hb u v w
    exact (iInf_le (fun C : Between source (target a b u v) => ENNReal.ofReal C.val.fisherLength) C).trans
      (ENNReal.ofReal_le_ofReal hf)
  · apply le_iInf
    intro C
    obtain ⟨w,hw⟩ := competitor_bound ha hb C
    exact (iInf_le (fun w => ENNReal.ofReal (SPDDistance.radius (diagonalLift a b u v w))) w).trans
      (ENNReal.ofReal_le_ofReal hw)

/-- Whenever the fiber radius has a minimizer, its projected real-power curve
attains the Fisher distance among all Gaussian curves with the same endpoints. -/
theorem minimizing_power {a b u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmin : ∀ k, SPDDistance.radius (diagonalLift a b u v w) ≤ SPDDistance.radius (diagonalLift a b u v k)) :
    distance a b u v = ENNReal.ofReal (SPDDistance.radius (diagonalLift a b u v w)) ∧
    ∃ (C : Between source (target a b u v)) (z : GaugeFrom 0),
      C.val.matrixLift z.val = SPDDistance.powerPath (diagonalLift a b u v w) ∧ z.val 1 = w ∧
      C.val.fisherLength = SPDDistance.radius (diagonalLift a b u v w) ∧
      ∀ P : Between source (target a b u v), C.val.fisherLength ≤ P.val.fisherLength := by
  have lower (P : Between source (target a b u v)) :
      SPDDistance.radius (diagonalLift a b u v w) ≤ P.val.fisherLength := by
    obtain ⟨k,hk⟩ := competitor_bound ha hb P
    exact (hmin k).trans hk
  obtain ⟨C,z,hC,hz,hf⟩ := projected_power ha hb u v w
  have eq := le_antisymm hf (lower C)
  refine ⟨?_,C,z,hC,hz,eq,fun P => eq.le.trans (lower P)⟩
  rw [distance_eq_fiber ha hb]
  exact le_antisymm (iInf_le _ w) (le_iInf fun k => ENNReal.ofReal_le_ofReal (hmin k))

/-- Equality of projected and lifted lengths forces equality of their
continuous speeds throughout the segment, including at its endpoints. -/
theorem projected_power_constant_speed {G : SPDDistance.M} (hG : G.PosDef)
    (C : GaussianCurve) {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z)
    (hpow : C.matrixLift z = SPDDistance.powerPath G) (hl : C.fisherLength = SPDDistance.radius G)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : Real.sqrt (C.fisherSq t) = SPDDistance.radius G := by
  have hs := (SPDDistance.powerPath_minimizes hG).2.2.2.2.1
  have le (s : ℝ) : Real.sqrt (C.fisherSq s) ≤ SPDDistance.radius G := by
    have hlift : Real.sqrt (C.liftedSq z s) = SPDDistance.radius G := by
      change Real.sqrt (SPDDistance.speedSq (C.matrixLift z) s) = _
      rw [hpow,hs]
    rw [← hlift]
    apply Real.sqrt_le_sqrt
    rw [C.path_decomposition ((hz.differentiable (by simp)) s)]
    have hd : 0 < C.p s*C.r s-(C.q s)^2 := by
      simpa [sym2,Matrix.det_fin_two,sq] using (C.positive s).det_pos
    exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
  apply (le t).antisymm
  by_contra! h
  have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0:ℝ)) (b := 1) (g := fun _ => SPDDistance.radius G) (by norm_num)
    C.fisherSq_continuous.sqrt.continuousOn continuousOn_const (fun s _ => le s) ⟨t,ht,h⟩
  have bad : C.fisherLength < SPDDistance.radius G := by
    simpa only [fisherLength,intervalIntegral.integral_const,sub_zero,one_smul] using strict
  exact (ne_of_lt bad) hl

/-- The squared Fisher distance on the witness slice equals half the scalar
spectral energy of its analytic minimizing branch. -/
theorem witness_distance_sq {a e w : ℝ} (ha : 0 < a)
    (hE : ∀ k, SpectralEnergy.logEnergy (diagonalLift a 2 e e k) = Stationarity.energy a e k)
    (hm : ∀ k, Stationarity.energy a e w ≤ Stationarity.energy a e k) :
    (distance a 2 e e).toReal^2 = Stationarity.energy a e w/2 := by
  have hmin (k : ℝ) : SPDDistance.radius (diagonalLift a 2 e e w) ≤
      SPDDistance.radius (diagonalLift a 2 e e k) :=
    Real.sqrt_le_sqrt (by simp only [hE]; linarith [hm k])
  rw [(minimizing_power ha (by norm_num) hmin).1,
    SPDDistance.radius, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hE]
  apply Real.sq_sqrt
  unfold Stationarity.energy
  positivity

open Filter in
theorem analytic_witness_distance :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (distance p.1 2 p.2 p.2).toReal^2 = Stationarity.energy p.1 p.2 (g p)/2 := by
  obtain ⟨g,hg,h0,hm⟩ := Stationarity.analytic_minimizer
  refine ⟨g,hg,h0,?_⟩
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [hp,hm,SpectralEnergy.eventually_witness_energy] with p ha hmin hE he
  exact witness_distance_sq ha hE (hmin he).2.1


end
end GaussianEndpoint.FisherDistance
