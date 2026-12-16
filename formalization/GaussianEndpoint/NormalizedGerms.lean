import GaussianEndpoint.BranchGerms
import GaussianEndpoint.NormalizedRatio
import GaussianEndpoint.NormalizedWitness

/-! Algebraic spectral data when all four normalized bivariate endpoint
parameters vary. The differential variable is the first covariance eigenvalue. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter MeromorphicGerm GermJet IntermediateField Stationarity SpectralEnergy
open scoped Topology IntermediateField Differential
noncomputable section

private theorem coefficient_reps {a : ℝ} (b u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let B := Coefficients a
    RepresentsIn B (fun t => S (t,b,u,v) 0) ∧
    RepresentsIn B (fun t => reciprocalRoot (t,b,u,v)) ∧
    RepresentsIn B (fun t => P (t,b,u,v) 0) ∧
    RepresentsIn B (fun t => linearCoeff (t,b,u,v)) ∧
    RepresentsIn B (fun t => quadCoeff (t,b,u,v)) := by
  let B := Coefficients a
  have t := coordinate_mem_coefficients a
  have c := RepresentsIn.const B
  have z := NormalizedJet.reciprocal_rep ha hb
  refine ⟨?_,z,?_,((c 1).div t |>.sub (c (1/b))).mul (c (u*v)),
    ((c 1).div t).add (c (1/b))⟩
  · have sq : RepresentsIn B (fun t => Real.sqrt (t*b)) := by simpa only [inv_inv] using z.inv
    exact (((((t.add (c 1)).mul (c (b+1))).add (c ((b+1)*u^2/2))).add
      (((t.add (c 1)).mul (c (v^2))).div (c 2))).add (c (0^2))).div sq
  · have first := ((t.add (c b)).add (c (u^2))).add (c (v^2))
    exact (first.add ((c ((1+u^2/2)^2+(0+u*v/2)^2)).div t)).add
      (c (((1+v^2/2)^2+(0-u*v/2)^2)/b))

private theorem normalized_spectral_data {a b u v : ℝ} {w U V r : ℝ → ℝ}
    (hb : 0 < b) (hab : b < a) (hm : 0 < u*v)
    (hw : AnalyticAt ℝ w a) (hU : AnalyticAt ℝ U a) (hV : AnalyticAt ℝ V a)
    (hl : AnalyticAt ℝ (Real.log ∘ U) a) (hm' : AnalyticAt ℝ (Real.log ∘ V) a)
    (hr : AnalyticAt ℝ r a) (hd : deriv r a ≠ 0)
    (stationary : ∀ᶠ t in 𝓝 a, Real.log (U t) = r t * Real.log (V t))
    (regular : ∀ᶠ t in 𝓝 a,
      let p : Params := (t,b,u,v)
      2 < low p (w t) ∧ low p (w t) < high p (w t) ∧
      U t = spectralArgument (high p (w t)) ∧ V t = spectralArgument (low p (w t)) ∧
      r t = algebraicRatio p (w t)) :
    ∃ d : SpectralLogData (Coefficients a) (At a),
      d.w = ofReal w hw ∧ d.R = ofReal r hr ∧ Transcendental (Coefficients a) d.w ∧
      Rep (d.lX^2 + d.lY^2) (fun t => Real.log (U t)^2 + Real.log (V t)^2) := by
  let B := Coefficients a
  let W := ofReal w hw
  let X := ofReal U hU
  let Y := ofReal V hV
  let R := ofReal r hr
  let x (t : ℝ) := high (t,b,u,v) (w t)
  let y (t : ℝ) := low (t,b,u,v) (w t)
  have ha := hb.trans hab
  obtain ⟨s₀,s₂,p₀,p₁,p₂⟩ := coefficient_reps b u v ha hb
  have hs₂ := s₂
  have hp₁ := p₁
  have hp₂ := p₂
  obtain ⟨s,Sb,sr⟩ := s₀
  obtain ⟨h,Hb,hr'⟩ := s₂
  obtain ⟨p,Pb,pr⟩ := p₀
  obtain ⟨d,Db,dr⟩ := p₁
  obtain ⟨q,Qb,qr⟩ := p₂
  have hn : h ≠ 0 := rep_ne hr' ((lt_mem_nhds ha).mono
    fun t ht => inv_ne_zero (Real.sqrt_pos.mpr (mul_pos ht hb)).ne')
  have dn : d ≠ 0 := rep_ne dr ((lt_mem_nhds hab).mono
    fun t ht => mul_ne_zero (sub_ne_zero.mpr (one_div_lt_one_div_of_lt hb ht).ne) hm.ne')
  have qn : q ≠ 0 := rep_ne qr ((lt_mem_nhds ha).mono
    fun t ht => (add_pos (one_div_pos.mpr ht) (one_div_pos.mpr hb)).ne')
  have w' : Rep W w := rfl
  have U' : Rep X U := rfl
  have V' : Rep Y V := rfl
  have vals : ∀ᶠ t in 𝓝 a, U t + (U t)⁻¹ = x t ∧ V t + (V t)⁻¹ = y t := by
    filter_upwards [regular] with t z
    exact ⟨z.2.2.1 ▸ (spectralArgument_reciprocal (z.1.trans z.2.1)).2,
      z.2.2.2.1 ▸ (spectralArgument_reciprocal z.1).2⟩
  have xr : Rep (X+X⁻¹) x := (rep_add U' (rep_inv U')).trans
    (Germ.coe_eq.mpr ((vals.filter_mono nhdsWithin_le_nhds).mono fun _ e => congrArg Complex.ofReal e.1))
  have yr : Rep (Y+Y⁻¹) y := (rep_add V' (rep_inv V')).trans
    (Germ.coe_eq.mpr ((vals.filter_mono nhdsWithin_le_nhds).mono fun _ e => congrArg Complex.ofReal e.2))
  have sEq : (X+X⁻¹)+(Y+Y⁻¹) = s+h*W^2 := rep_eq (rep_add xr yr)
    (rep_add sr (rep_mul hr' (rep_pow w' 2))) (regular.mono fun t z =>
      (roots z.2.1).1.trans (sum_poly _ _))
  have pEq : (X+X⁻¹)*(Y+Y⁻¹) = p+d*W+q*W^2 := rep_eq (rep_mul xr yr)
    (rep_add (rep_add pr (rep_mul dr w')) (rep_mul qr (rep_pow w' 2)))
    (regular.mono fun t z => (roots z.2.1).2.trans (product_poly _ _))
  have z := regular.self_of_nhds
  have Upos : 0 < U a := z.2.2.1 ▸ spectralArgument_pos (z.1.trans z.2.1)
  have Vpos : 0 < V a := z.2.2.2.1 ▸ spectralArgument_pos z.1
  have logpos : Real.log (V a) ≠ 0 := z.2.2.2.1 ▸ (spectralLog_pos z.1).ne'
  have nX := ofReal_ne_zero hU Upos.ne'
  have nY := ofReal_ne_zero hV Vpos.ne'
  let F := B⟮W⟯
  let : Algebra ℂ F := ((algebraMap B F).comp (algebraMap ℂ B)).toAlgebra
  let : IsScalarTower ℂ F (At a) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A := (algebraicClosure F (At a)).restrictScalars ℂ
  obtain ⟨aX,aY⟩ := spectral_arguments_algebraic_over_parameter
    (⟨s,Sb⟩ : B) ⟨h,Hb⟩ ⟨p,Pb⟩ ⟨d,Db⟩ ⟨q,Qb⟩ W X Y nX nY sEq pEq
  have incl : B ≤ A := fun c hc => (algebraicClosure F (At a)).algebraMap_mem (algebraMap B F ⟨c,hc⟩)
  have ru : RepresentsIn A U := RepresentsIn.of_mem (mem_algebraicClosure_iff.mpr aX)
  have rv : RepresentsIn A V := RepresentsIn.of_mem (mem_algebraicClosure_iff.mpr aY)
  have rw' : RepresentsIn A w := RepresentsIn.of_mem (hf := hw)
    ((algebraicClosure F (At a)).algebraMap_mem (AdjoinSimple.gen B W))
  have rx := (ru.add ru.inv).congr (vals.mono fun _ a => a.1)
  have ry := (rv.add rv.inv).congr (vals.mono fun _ a => a.2)
  let c := RepresentsIn.const A
  have gap (r : ℝ) : 2 * spectralArgument r - r = Real.sqrt (r^2-4) := by unfold spectralArgument; ring
  have gx := (((c 2).mul ru).sub rx).congr (regular.mono fun t z => z.2.2.1 ▸ gap (x t))
  have gy := (((c 2).mul rv).sub ry).congr (regular.mono fun t z => z.2.2.2.1 ▸ gap (y t))
  have sw := ((c 2).mul (hs₂.mono incl)).mul rw'
  have pw := (hp₁.mono incl).add (((c 2).mul (hp₂.mono incl)).mul rw')
  have ratio := ((((sw.mul ry).sub pw).mul gx).div (((sw.mul rx).sub pw).mul gy))
  have ar : IsAlgebraic F R := mem_algebraicClosure_iff.mp ((ratio.congr
    (regular.mono fun _ z => z.2.2.2.2.symm)).mem hr)
  have deriv_ne : R′ ≠ 0 := by
    change derivation a (ofReal r hr) ≠ 0
    rw [derivation_ofReal]; exact ofReal_ne_zero hr.deriv hd
  have logeq : ofReal (Real.log ∘ U) hl = R * ofReal (Real.log ∘ V) hm' := by
    rw [← ofReal_mul]; exact ofReal_eq stationary
  let data : SpectralLogData B (At a) :=
    ⟨⟨s,Sb⟩,⟨h,Hb⟩,⟨p,Pb⟩,⟨d,Db⟩,⟨q,Qb⟩,W,X,Y,R,ofReal _ hl,ofReal _ hm',
      fun eq => hn (congrArg Subtype.val eq),fun eq => dn (congrArg Subtype.val eq),
      fun eq => qn (congrArg Subtype.val eq),nX,nY,sEq,pEq,ar,deriv_ne,logeq,
      BranchGerms.log_derivative hU hl Upos.ne', BranchGerms.log_derivative hV hm' Vpos.ne'⟩
  have rL : Rep data.lX (Real.log ∘ U) := rfl
  have rM : Rep data.lY (Real.log ∘ V) := rfl
  exact ⟨data,rfl,rfl,base_obstruction data (ofReal_ne_zero hm' logpos),
    rep_add (rep_pow rL 2) (rep_pow rM 2)⟩

/-- Use the same spectral logarithms for the stationary ratio, algebraic recovery
of the minimizer, and the value of the energy on its analytic branch. -/
theorem minimizing_spectral_energy :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
      ∀ᶠ p in 𝓝 base, positiveMeans p →
        (let energy := fun w => logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w)
         (∀ w, energy (g p) ≤ energy w) ∧ (∀ w, energy w = energy (g p) ↔ w = g p)) ∧
        ∃ hw : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
        ∃ hr : AnalyticAt ℝ (fun t => ratio g (t,p.2)) p.1,
        ∃ d : SpectralLogData (Coefficients p.1) (At p.1),
          d.w = ofReal _ hw ∧ d.R = ofReal _ hr ∧ Transcendental (Coefficients p.1) d.w ∧
          IsAlgebraic (Coefficients p.1)⟮d.R⟯ d.w ∧
          Rep (d.lX^2 + d.lY^2) (fun t => E (t,p.2) (g (t,p.2)) / 2) := by
  obtain ⟨g,hg,h0,hm⟩ := analytic_minimizer
  refine ⟨g,hg,h0,?_⟩
  have conditions := second_variance_pos.and (variance_order.and (regular.and hm))
  obtain ⟨hl,hm'⟩ := logs_on_branch hg h0
  filter_upwards [conditions.eventually_nhds,hg.eventually_analyticAt,hl.analyticAt.eventually_analyticAt,
    hm'.analyticAt.eventually_analyticAt,varying_ratio hg h0,
    NormalizedRatio.nearby_ratio_separation.eventually_nhds]
    with p nh ag al am hd hsep hp
  obtain ⟨b,ab,reg,hmin⟩ := nh.self_of_nhds
  obtain ⟨_,least,unique,_⟩ := hmin hp
  have eq (w : ℝ) := logEnergy_eq (b.trans ab) b (reg w).1 ((reg w).2.1.trans (reg w).2.2)
  have sl : AnalyticAt ℝ (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have hw := ag.comp (f := fun t : ℝ => (t,p.2)) sl
  have hr := (al.div am (spectralLog_pos (reg (g p)).1).ne').comp (f := fun t : ℝ => (t,p.2)) sl
  refine ⟨⟨fun w => by dsimp only; rw [eq,eq]; exact least w,
    fun w => by dsimp only; rw [eq,eq]; exact unique w⟩,hw,hr,?_⟩
  let U (t : ℝ) := spectralArgument (high (t,p.2) (g (t,p.2)))
  let V (t : ℝ) := spectralArgument (low (t,p.2) (g (t,p.2)))
  have hL : AnalyticAt ℝ (Real.log ∘ U) p.1 := al.comp (f := fun t : ℝ => (t,p.2)) sl
  have hM : AnalyticAt ℝ (Real.log ∘ V) p.1 := am.comp (f := fun t : ℝ => (t,p.2)) sl
  have regs := sl.continuousAt.tendsto.eventually nh
  have hU : AnalyticAt ℝ U p.1 := by
    apply hL.contDiffAt.exp.analyticAt.congr
    filter_upwards [regs] with t h
    obtain ⟨hy,hy3,hx3⟩ := h.2.2.1 (g (t,p.2))
    exact Real.exp_log (spectralArgument_pos (hy.trans (hy3.trans hx3)))
  have hV : AnalyticAt ℝ V p.1 := by
    apply hM.contDiffAt.exp.analyticAt.congr
    filter_upwards [regs] with t h
    exact Real.exp_log (spectralArgument_pos (h.2.2.1 (g (t,p.2))).1)
  have crit : ∀ᶠ t in 𝓝 p.1, let q := (t,p.2)
      2 < low q (g q) ∧ low q (g q) < high q (g q) ∧
      ratio g q = algebraicRatio q (g q) ∧ NormalizedRatio.Envelope q (g q) (ratio g q) := by
    filter_upwards [regs] with t h
    obtain ⟨b,ab,reg,hm⟩ := h
    obtain ⟨hy,hy3,hx3⟩ := reg (g (t,p.2))
    have hc := ((hm hp).1 _).mpr rfl
    exact ⟨hy,hy3.trans hx3,(div_eq_iff (spectralLog_pos hy).ne').mpr
      (critical_ratio b ab hp hy (hy3.trans hx3) hc),
      NormalizedRatio.envelope_of_critical b ab hp hy (hy3.trans hx3) hc⟩
  obtain ⟨d,ew,er,ht,logs⟩ := normalized_spectral_data b ab hp hw hU hV hL hM hr hd
    (crit.mono fun t h => (div_mul_cancel₀ _ (spectralLog_pos h.1).ne').symm)
    (crit.mono fun t h => ⟨h.1,h.2.1,rfl,rfl,h.2.2.1⟩)
  refine ⟨d,ew,er,ht,?_,?_⟩
  · rw [ew,er]
    exact NormalizedRatio.ratio_recovers_germ (b.trans ab) b hw hr
      ((sl.continuousAt.tendsto.eventually hsep).mono fun _ h => h hp)
      (crit.mono fun _ h => h.2.2.2) (mem_adjoin_simple_self (Coefficients p.1) (ofReal _ hr))
  · simp only [E, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact logs

/-- The actual jointly analytic global minimizer, with the stationary spectral
logarithm data in the differential field of the first covariance eigenvalue. -/
theorem minimizing_log_data :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
      ∀ᶠ p in 𝓝 base, positiveMeans p →
        (let energy := fun w => logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w)
         (∀ w, energy (g p) ≤ energy w) ∧ (∀ w, energy w = energy (g p) ↔ w = g p)) ∧
        ∃ hw : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
        ∃ hr : AnalyticAt ℝ (fun t => ratio g (t,p.2)) p.1,
        ∃ d : SpectralLogData (Coefficients p.1) (At p.1),
          d.w = ofReal _ hw ∧ d.R = ofReal _ hr ∧ Transcendental (Coefficients p.1) d.w := by
  obtain ⟨g,hg,h0,hn⟩ := minimizing_spectral_energy
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [hn] with p hp huv
  obtain ⟨min,hw,hr,d,ew,er,ht,_⟩ := hp huv
  exact ⟨min,hw,hr,d,ew,er,ht⟩

/-- Adjoining the stationary log ratio makes the minimizing coordinate algebraic
over the enlarged coefficient field. -/
theorem minimizing_spectral_data :
    ∃ g : Params → ℝ, AnalyticAt ℝ g base ∧ g base = 0 ∧
      ∀ᶠ p in 𝓝 base, positiveMeans p →
        (let M := fun w => logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w)
         (∀ w, M (g p) ≤ M w) ∧ (∀ w, M w = M (g p) ↔ w = g p)) ∧
        ∃ hw : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
        ∃ d : SpectralLogData (Coefficients p.1) (At p.1),
          d.w = ofReal _ hw ∧ Transcendental (Coefficients p.1) d.w ∧
            IsAlgebraic (Coefficients p.1)⟮d.R⟯ d.w := by
  obtain ⟨g,hg,h0,hn⟩ := minimizing_spectral_energy
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [hn] with p hp huv
  obtain ⟨min,hw,_,d,ew,_,ht,hr,_⟩ := hp huv
  exact ⟨min,hw,d,ew,ht,hr⟩

end
end GaussianEndpoint.NormalizedWitness
