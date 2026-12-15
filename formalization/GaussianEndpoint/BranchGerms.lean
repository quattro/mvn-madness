import GaussianEndpoint.MeromorphicGerm
import GaussianEndpoint.Witness

/-! Specialization of the two-logarithm identities to the differential field
of complex-valued meromorphic germs of the moving endpoint. -/
namespace GaussianEndpoint.BranchGerms
open MeromorphicGerm Filter Stationarity
open scoped Topology Differential
noncomputable section

theorem log_derivative {a : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a)
    (hl : AnalyticAt ℝ (Real.log ∘ f) a) (hn : f a ≠ 0) :
    (ofReal (Real.log ∘ f) hl)′ = (ofReal f hf)′ / ofReal f hf := by
  change derivation a _ = derivation a _ / _
  rw [derivation_ofReal, derivation_ofReal, ← ofReal_div hf.deriv hf hn]
  apply ofReal_eq
  filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hn] with t ht h
  exact Real.deriv_log_comp_eq_logDeriv ht.differentiableAt h

/-- Germs are represented by the actual fiber, reciprocal spectral arguments and
their real logarithms on a real endpoint slice. -/
structure Data (g : (ℝ × ℝ) → ℝ) (a e : ℝ) where
  gauge : AnalyticAt ℝ (fun t => g (t,e)) a
  argX : AnalyticAt ℝ (branchX g e) a
  argY : AnalyticAt ℝ (branchY g e) a
  logX : AnalyticAt ℝ (Real.log ∘ branchX g e) a
  logY : AnalyticAt ℝ (Real.log ∘ branchY g e) a
  ratio : AnalyticAt ℝ (branchR g e) a

def Data.w {g a e} (d : Data g a e) := ofReal _ d.gauge
def Data.X {g a e} (d : Data g a e) := ofReal _ d.argX
def Data.Y {g a e} (d : Data g a e) := ofReal _ d.argY
def Data.L {g a e} (d : Data g a e) := ofReal _ d.logX
def Data.M {g a e} (d : Data g a e) := ofReal _ d.logY
def Data.R {g a e} (d : Data g a e) := ofReal _ d.ratio

/-- The actual unique minimizing branch gives meromorphic spectral functions
and logarithms satisfying the field identities, including a nonzero derivative
of the ratio. -/
theorem minimizing_germs :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
       (∀ w, energy p.1 p.2 (g p) ≤ energy p.1 p.2 w) ∧
       ∃ d : Data g p.1 p.2, d.X ≠ 0 ∧ d.Y ≠ 0 ∧ d.M ≠ 0 ∧
         d.L′ = d.X′/d.X ∧ d.M′ = d.Y′/d.Y ∧ d.L = d.R*d.M ∧ d.R′ ≠ 0 := by
  obtain ⟨g, hg, hg0, hmin⟩ := analytic_minimizer
  obtain ⟨hx, hy⟩ := logs_on_branch_contDiff hg hg0
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 2 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  have regular : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0),
      0 < branchX g p.2 p.1 ∧ 0 < branchY g p.2 p.1 ∧
      0 < Real.log (branchY g p.2 p.1) ∧ (p.2 ≠ 0 →
      branchRatio g (p.1,p.2) = branchR g p.2 p.1) := by
    filter_upwards [eventually_regular, hmin, ht] with p hreg hm hT
    obtain ⟨hy, hy3, hx3⟩ := hreg (g p)
    have hxy := hy3.trans hx3
    have hlog := spectralLog_pos hy
    refine ⟨spectralArgument_pos (hy.trans hxy), spectralArgument_pos hy, hlog, fun he => ?_⟩
    exact (div_eq_iff hlog.ne').2 (critical_ratio hT he hy hxy (((hm he).1 _).2 rfl))
  refine ⟨g,hg,hg0,?_⟩
  filter_upwards [hg.eventually_analyticAt, hx.analyticAt.eventually_analyticAt,
    hy.analyticAt.eventually_analyticAt, regular.eventually_nhds, hmin,
    eventually_branchRatio_deriv_ne_zero hg hg0] with p hga hx hy hreg hm hd he
  have sl : AnalyticAt ℝ (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have hp := sl.continuousAt.tendsto.eventually hreg
  have h₀ := hreg.self_of_nhds
  have hL : AnalyticAt ℝ (Real.log ∘ branchX g p.2) p.1 := hx.comp (f := fun t : ℝ => (t,p.2)) sl
  have hM : AnalyticAt ℝ (Real.log ∘ branchY g p.2) p.1 := hy.comp (f := fun t : ℝ => (t,p.2)) sl
  have hX : AnalyticAt ℝ (branchX g p.2) p.1 := by
    apply hL.contDiffAt.exp.analyticAt.congr
    exact hp.mono fun _ h => Real.exp_log h.1
  have hY : AnalyticAt ℝ (branchY g p.2) p.1 := by
    apply hM.contDiffAt.exp.analyticAt.congr
    exact hp.mono fun _ h => Real.exp_log h.2.1
  have hr : (fun t => branchRatio g (t,p.2)) =ᶠ[𝓝 p.1] branchR g p.2 :=
    hp.mono fun _ h => h.2.2.2 he
  have hR : AnalyticAt ℝ (branchR g p.2) p.1 :=
    (hL.div hM h₀.2.2.1.ne').congr hr
  let d : Data g p.1 p.2 := ⟨hga.comp sl,hX,hY,hL,hM,hR⟩
  refine ⟨(hm he).2.1, d, ofReal_ne_zero hX h₀.1.ne', ofReal_ne_zero hY h₀.2.1.ne',
    ofReal_ne_zero hM h₀.2.2.1.ne',
    log_derivative hX hL h₀.1.ne', log_derivative hY hM h₀.2.1.ne', ?_, ?_⟩
  · change ofReal _ hL = ofReal _ hR * ofReal _ hM
    rw [← ofReal_mul]
    apply ofReal_eq
    filter_upwards [hp, hr] with t h₁ h₂
    exact (div_eq_iff h₁.2.2.1.ne').mp h₂
  · change derivation p.1 (ofReal _ hR) ≠ 0
    rw [derivation_ofReal]
    exact ofReal_ne_zero hR.deriv (hr.deriv_eq ▸ hd)

end
end GaussianEndpoint.BranchGerms
