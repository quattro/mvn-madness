import GaussianEndpoint.NormalizedEnergy

/-! The witness with covariance diag(t, 2) and mean (e, e) is a restriction of
the normalized family. We specialize its minimizer and recover both spectral
logarithms along each nearby nonzero mean slice. -/
namespace GaussianEndpoint.Stationarity
open Filter NormalizedWitness
open scoped Topology ContDiff
noncomputable section

/-- The spectral roots stay regular on the entire real fiber for all nearby parameters.
Evaluating the polynomial at 2 and 3 separates its roots uniformly in w. -/
theorem eventually_regular :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), ∀ w,
      2 < lowRoot p.1 p.2 w ∧ lowRoot p.1 p.2 w < 3 ∧ 3 < highRoot p.1 p.2 w := by
  simpa only [standardSlice_low, standardSlice_high] using
    standardSlice_analytic.continuousAt.tendsto.eventually regular

/-- The exact confinement interval for every regular critical point on the perturbed slice. -/
theorem critical_point_confined {t e w : ℝ} (ht : 2 < t) (he : e ≠ 0)
    (hy : 2 < lowRoot t e w) (hxy : lowRoot t e w < highRoot t e w)
    (hcrit : deriv (energy t e) w = 0) :
    0 < w ∧ w < e ^ 2 * (t - 2) / (2 * (t + 2)) := by
  have conf := confined (p := standardSlice (t, e)) (w := w) (by norm_num [standardSlice]) ht
    (standardSlice_positive (t, e) he)
    (by rw [standardSlice_low]; exact hy)
    (by rw [standardSlice_low, standardSlice_high]; exact hxy)
    (by rw [standardSlice_energy]; exact hcrit)
  have bound : confinementEnd (standardSlice (t, e)) = e ^ 2 * (t - 2) / (2 * (t + 2)) := by
    have ht0 : 0 < t := by linarith
    simp only [confinementEnd, linearCoeff, quadCoeff, standardSlice]
    field_simp
    ring
  rwa [bound] at conf

theorem eventually_critical_point_confined :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 → ∀ w, deriv (energy p.1 p.2) w = 0 →
      0 < w ∧ w < p.2 ^ 2 * (p.1 - 2) / (2 * (p.1 + 2)) := by
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), 2 < p.1 := continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [eventually_regular, ht] with p hreg ht he w hcrit
  obtain ⟨hy, hy3, hx3⟩ := hreg w
  exact critical_point_confined ht he hy (hy3.trans hx3) hcrit

/-- On the perturbed witness, the analytic branch supplies the unique critical point and
the unique global minimum on the full fiber, with positive second derivative. -/
theorem analytic_minimizer :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8, 0) ∧ g (8, 0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 →
        (∀ w, deriv (energy p.1 p.2) w = 0 ↔ w = g p) ∧
        (∀ w, energy p.1 p.2 (g p) ≤ energy p.1 p.2 w) ∧
        (∀ w, energy p.1 p.2 w = energy p.1 p.2 (g p) ↔ w = g p) ∧
        0 < deriv (deriv (energy p.1 p.2)) (g p) := by
  obtain ⟨g, hg, hg0, hm⟩ := NormalizedWitness.analytic_minimizer
  refine ⟨g ∘ standardSlice, hg.comp (f := standardSlice) standardSlice_analytic, hg0, ?_⟩
  simpa only [standardSlice_energy, Function.comp_apply] using on_standardSlice hm

private abbrev Parameters := ℝ × ℝ

/-- Extend a branch off the slice by ignoring the second variance and second mean. -/
private def extendBranch (g : Parameters → ℝ) (p : Params) := g (p.1, p.2.2.1)

private theorem extendBranch_analytic {g : Parameters → ℝ} (hg : AnalyticAt ℝ g (8, 0)) :
    AnalyticAt ℝ (extendBranch g) base :=
  hg.comp (f := fun p : Params => (p.1, p.2.2.1)) (by apply ContDiffAt.analyticAt; fun_prop)

theorem logs_on_branch_contDiff {g : Parameters → ℝ} (hg : AnalyticAt ℝ g (8, 0))
    (hg0 : g (8, 0) = 0) :
    ContDiffAt ℝ ω (fun p : Parameters => spectralLog (highRoot p.1 p.2 (g p))) (8, 0) ∧
    ContDiffAt ℝ ω (fun p : Parameters => spectralLog (lowRoot p.1 p.2 (g p))) (8, 0) := by
  obtain ⟨hx, hy⟩ := logs_on_branch (extendBranch_analytic hg) hg0
  have sl : ContDiffAt ℝ ω standardSlice (8, 0) := standardSlice_analytic.contDiffAt
  simpa only [Function.comp_def, standardSlice_high, standardSlice_low] using!
    And.intro (hx.comp (f := standardSlice) (8, 0) sl) (hy.comp (f := standardSlice) (8, 0) sl)

/-- The nonzero derivative persists jointly under small perturbations of the parameters. -/
theorem eventually_branchRatio_deriv_ne_zero {g : (ℝ × ℝ) → ℝ} (hg : AnalyticAt ℝ g (8, 0))
    (hg0 : g (8, 0) = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), deriv (fun t => branchRatio g (t, p.2)) p.1 ≠ 0 := by
  have near := varying_ratio (extendBranch_analytic hg) hg0
  filter_upwards [standardSlice_analytic.continuousAt.tendsto.eventually near] with p h
  have eq : (fun t => ratio (extendBranch g) (t, (standardSlice p).2)) =
      fun t => branchRatio g (t, p.2) := funext fun t => standardSlice_ratio (extendBranch g) (t, p.2)
  rw [eq] at h
  exact h

def sumSlope (t w : ℝ) : ℝ := 2 * w / Real.sqrt (2 * t)

def productSlope (t e w : ℝ) : ℝ :=
  (1 / t - 1 / 2) * e ^ 2 + 2 * (1 / t + 1 / 2) * w

/-- The ratio from the paper's stationarity equation, expressed purely in roots, their
quadratic-invariant slopes, and square roots. -/
def algebraicRatio (t e w : ℝ) : ℝ :=
  let x := highRoot t e w
  let y := lowRoot t e w
  let dS := sumSlope t w
  let dP := productSlope t e w
  (-(((dP - y * dS) / (x - y)) / Real.sqrt (y ^ 2 - 4))) /
    (((x * dS - dP) / (x - y)) / Real.sqrt (x ^ 2 - 4))

private theorem standardSlice_algebraicRatio {t e w : ℝ} (hxy : lowRoot t e w < highRoot t e w) :
    NormalizedWitness.algebraicRatio (standardSlice (t, e)) w = algebraicRatio t e w := by
  have ds : 2 * reciprocalRoot (standardSlice (t, e)) * w = sumSlope t w := by
    simp only [standardSlice, reciprocalRoot, sumSlope, mul_comm t (2 : ℝ), div_eq_mul_inv]
    ring
  have dp : linearCoeff (standardSlice (t, e)) + 2 * quadCoeff (standardSlice (t, e)) * w =
      productSlope t e w := by
    simp only [standardSlice, linearCoeff, quadCoeff, productSlope, sq]
  simp only [NormalizedWitness.algebraicRatio, standardSlice_high, standardSlice_low, ds, dp,
    algebraicRatio]
  have gap := sub_ne_zero.mpr hxy.ne'
  conv_rhs => rw [← neg_div, ← neg_div, neg_sub, div_div_div_comm, div_div_div_cancel_right₀ gap]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- At a regular critical point, the ratio of logarithms is the explicit algebraic ratio. -/
theorem critical_ratio {t e w : ℝ} (ht : 2 < t) (he : e ≠ 0) (hy : 2 < lowRoot t e w)
    (hxy : lowRoot t e w < highRoot t e w) (hcrit : deriv (energy t e) w = 0) :
    spectralLog (highRoot t e w) = algebraicRatio t e w * spectralLog (lowRoot t e w) := by
  have ratio := NormalizedWitness.critical_ratio (p := standardSlice (t, e)) (w := w)
    (by norm_num [standardSlice]) ht (standardSlice_positive (t, e) he)
    (by rw [standardSlice_low]; exact hy)
    (by rw [standardSlice_low, standardSlice_high]; exact hxy)
    (by rw [standardSlice_energy]; exact hcrit)
  rwa [standardSlice_algebraicRatio hxy, standardSlice_high, standardSlice_low] at ratio

/-- Functions along a fixed-mean slice of the jointly analytic critical branch. -/
def branchX (g : (ℝ × ℝ) → ℝ) (e t : ℝ) : ℝ :=
  spectralArgument (highRoot t e (g (t, e)))

def branchY (g : (ℝ × ℝ) → ℝ) (e t : ℝ) : ℝ :=
  spectralArgument (lowRoot t e (g (t, e)))

def branchR (g : (ℝ × ℝ) → ℝ) (e t : ℝ) : ℝ :=
  algebraicRatio t e (g (t, e))

/-- Differentiate the stationarity relation as an equality of germs along the minimizing
branch. The derivatives of X and Y enter through their logarithmic derivatives. -/
theorem recover_logs {X Y R : ℝ → ℝ} {t dX dY dR : ℝ}
    (hX : HasDerivAt X dX t) (hY : HasDerivAt Y dY t) (hR : HasDerivAt R dR t)
    (hx : X t ≠ 0) (hy : Y t ≠ 0) (hr : dR ≠ 0)
    (hstat : (fun s => Real.log (X s)) =ᶠ[𝓝 t] (fun s => R s * Real.log (Y s))) :
    Real.log (Y t) = (dX / X t - R t * (dY / Y t)) / dR ∧
      Real.log (X t) = R t * ((dX / X t - R t * (dY / Y t)) / dR) := by
  have hd := (hX.log hx).unique ((hR.mul (hY.log hy)).congr_of_eventuallyEq hstat)
  have he : Real.log (Y t) = (dX / X t - R t * (dY / Y t)) / dR := by
    apply (eq_div_iff hr).mpr
    linarith
  exact ⟨he, hstat.eq_of_nhds.trans (congrArg (R t * ·) he)⟩

/-- On the actual analytic minimizing branch and each nearby nonzero mean slice, the
algebraic ratio has nonvanishing t-derivative. Both logarithms are recovered from
logarithmic derivatives of the algebraic arguments and the ratio. -/
theorem minimizing_branch_log_recovery :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8, 0) ∧ g (8, 0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8, 0), p.2 ≠ 0 →
        (∀ w, energy p.1 p.2 (g p) ≤ energy p.1 p.2 w) ∧
        let X := branchX g p.2
        let Y := branchY g p.2
        let R := branchR g p.2
        let t := p.1
        deriv R t ≠ 0 ∧
        Real.log (Y t) = (deriv X t / X t - R t * (deriv Y t / Y t)) / deriv R t ∧
        Real.log (X t) = R t * ((deriv X t / X t - R t * (deriv Y t / Y t)) / deriv R t) := by
  obtain ⟨g, hg, hg0, hmin⟩ := analytic_minimizer
  have ht : ∀ᶠ p : Parameters in 𝓝 (8, 0), 2 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  have hstat : ∀ᶠ p : Parameters in 𝓝 (8, 0), p.2 ≠ 0 →
      Real.log (branchX g p.2 p.1) = branchR g p.2 p.1 * Real.log (branchY g p.2 p.1) := by
    filter_upwards [ht, hmin, eventually_regular] with p ht hm hreg he
    obtain ⟨hy, hy3, hx3⟩ := hreg (g p)
    exact critical_ratio ht he hy (hy3.trans hx3) (((hm he).1 (g p)).mpr rfl)
  obtain ⟨hx, hy⟩ := logs_on_branch_contDiff hg hg0
  have hargs : ∀ᶠ p : Parameters in 𝓝 (8, 0),
      0 < branchX g p.2 p.1 ∧ 0 < branchY g p.2 p.1 ∧ 0 < Real.log (branchY g p.2 p.1) := by
    filter_upwards [eventually_regular] with p hr
    obtain ⟨hyl, hy3, hx3⟩ := hr (g p)
    exact ⟨spectralArgument_pos (hyl.trans (hy3.trans hx3)), spectralArgument_pos hyl, spectralLog_pos hyl⟩
  have hX : ContDiffAt ℝ ω (fun p : Parameters => branchX g p.2 p.1) (8, 0) := by
    apply hx.exp.congr_of_eventuallyEq
    filter_upwards [hargs] with p hp
    exact (Real.exp_log hp.1).symm
  have hY : ContDiffAt ℝ ω (fun p : Parameters => branchY g p.2 p.1) (8, 0) := by
    apply hy.exp.congr_of_eventuallyEq
    filter_upwards [hargs] with p hp
    exact (Real.exp_log hp.2.1).symm
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [hmin, (hstat.and hargs).eventually_nhds, hX.eventually (by simp),
    hY.eventually (by simp), eventually_branchRatio_deriv_ne_zero hg hg0] with p hm hnear hx' hy' hnon he
  have hpath : DifferentiableAt ℝ (fun t : ℝ => (t, p.2)) p.1 := by fun_prop
  have hnear' := hpath.continuousAt.tendsto.eventually hnear
  have hs : (fun t => Real.log (branchX g p.2 t)) =ᶠ[𝓝 p.1]
      (fun t => branchR g p.2 t * Real.log (branchY g p.2 t)) :=
    hnear'.mono (fun _ hh => hh.1 he)
  have hR : (fun t => branchRatio g (t, p.2)) =ᶠ[𝓝 p.1] branchR g p.2 := by
    filter_upwards [hnear'] with t hh
    exact (div_eq_iff hh.2.2.2.ne').mpr (hh.1 he)
  have hDX : DifferentiableAt ℝ (branchX g p.2) p.1 :=
    (hx'.differentiableAt (by simp)).comp (f := fun t : ℝ => (t, p.2)) p.1 hpath
  have hDY : DifferentiableAt ℝ (branchY g p.2) p.1 :=
    (hy'.differentiableAt (by simp)).comp (f := fun t : ℝ => (t, p.2)) p.1 hpath
  obtain ⟨hxp, hyp, hlp⟩ := hnear.self_of_nhds.2
  have hDR : DifferentiableAt ℝ (branchR g p.2) p.1 := by
    apply DifferentiableAt.congr_of_eventuallyEq _ hR.symm
    exact (hDX.log hxp.ne').div (hDY.log hyp.ne') hlp.ne'
  have hn := hR.deriv_eq ▸ hnon
  exact ⟨(hm he).2.1, hn, recover_logs hDX.hasDerivAt hDY.hasDerivAt hDR.hasDerivAt
    hxp.ne' hyp.ne' hn hs⟩

end
end GaussianEndpoint.Stationarity
