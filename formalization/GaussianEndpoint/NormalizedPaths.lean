import GaussianEndpoint.NormalizedWitness
import GaussianEndpoint.FisherArcOutput

/-! Geometry of every minimizing path in the four-dimensional normalized endpoint chart. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter MeromorphicGerm HorizontalMetric FisherDistance OutputGermField
open scoped Topology
noncomputable section

def IsPathMinimizer (p : Params) (C : GaussianCurve) : Prop :=
  ∃ ends : C.coordinates 0 = source ∧ C.coordinates 1 = target p.1 p.2.1 p.2.2.1 p.2.2.2,
    IsMinimizer (⟨C,ends⟩ : GaussianCurve.Between source (target p.1 p.2.1 p.2.2.1 p.2.2.2))

def endpoint (p : Params) (w : ℝ) := diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w

def uniquelyMinimizes (p : Params) (w : ℝ) : Prop :=
  (∀ k, SpectralEnergy.logEnergy (endpoint p w) ≤ SpectralEnergy.logEnergy (endpoint p k)) ∧
  (∀ k, SpectralEnergy.logEnergy (endpoint p k) = SpectralEnergy.logEnergy (endpoint p w) ↔ k = w)

theorem path_values {p : Params} {w : ℝ} {C : GaussianCurve}
    (ha : 0 < p.1) (hb : 0 < p.2.1) (hm : IsPathMinimizer p C) (hmin : uniquelyMinimizes p w) :
    (∀ s ∈ Set.Icc 0 1, C.matrixLift (C.horizontalGauge 0 0) s = SPDDistance.powerPath (endpoint p w) s) ∧
    C.fisherLength = SPDDistance.radius (endpoint p w) := by
  obtain ⟨ends,hC⟩ := hm
  let P : GaussianCurve.Between source (target p.1 p.2.1 p.2.2.1 p.2.2.2) := ⟨C,ends⟩
  obtain ⟨lo,only⟩ := hmin
  refine ⟨(minimizer_lift_eq ha hb lo (fun k h => (only k).1 h) P hC).2,?_⟩
  have hR (k : ℝ) : SPDDistance.radius (endpoint p w) ≤ SPDDistance.radius (endpoint p k) :=
    Real.sqrt_le_sqrt (by linarith [lo k])
  obtain ⟨_,Q,_,_,_,hl,hq⟩ := minimizing_power ha hb hR
  exact (le_antisymm (hC.1 Q) (hq P)).trans hl

theorem path_exists {p : Params} {w : ℝ} (ha : 0 < p.1) (hb : 0 < p.2.1)
    (hm : uniquelyMinimizes p w) : ∃ C, IsPathMinimizer p C := by
  have hR (k : ℝ) : SPDDistance.radius (endpoint p w) ≤ SPDDistance.radius (endpoint p k) :=
    Real.sqrt_le_sqrt (by linarith [hm.1 k])
  obtain ⟨_,C,z,hpow,_,hl,hmin⟩ := minimizing_power ha hb hR
  have hG := diagonalLift_posDef p.1 p.2.1 p.2.2.1 p.2.2.2 w ha hb
  exact ⟨C.val,C.property,hmin,fun t ht =>
    (projected_power_constant_speed hG C.val z.property.1 hpow hl ht).trans hl.symm⟩

theorem positive_variances : ∀ᶠ p : Params in 𝓝 base, 0 < p.1 ∧ 0 < p.2.1 := by
  exact (continuousAt_const.eventually_lt (show ContinuousAt (fun p : Params => p.1) base by fun_prop) (by norm_num)).and
    (continuousAt_const.eventually_lt (show ContinuousAt (fun p : Params => p.2.1) base by fun_prop) (by norm_num))

/-- Every regular endpoint admits a minimizing Gaussian curve, and all such
constant-speed curves agree at each path fraction. -/
theorem unique_minimizing_path :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∃ C : GaussianCurve, IsPathMinimizer p C ∧ ∀ P : GaussianCurve, IsPathMinimizer p P →
        ∀ s ∈ Set.Icc 0 1, P.coordinates s = C.coordinates s := by
  obtain ⟨g,_,_,near⟩ := analytic_minimizer
  filter_upwards [near,positive_variances,regular] with p hm hpos hreg huv
  obtain ⟨_,least,unique,_⟩ := hm huv
  have hE (k : ℝ) := logEnergy_eq (p := p) hpos.1 hpos.2
    (hreg k).1 ((hreg k).2.1.trans (hreg k).2.2)
  have hmin : uniquelyMinimizes p (g p) := by
    exact ⟨fun k => by simpa only [endpoint,hE] using least k,
      fun k => by simpa only [endpoint,hE] using unique k⟩
  obtain ⟨C,hC⟩ := path_exists hpos.1 hpos.2 hmin
  refine ⟨C,hC,?_⟩
  intro P hP s hs
  have hc := (path_values hpos.1 hpos.2 hC hmin).1 s hs
  have hp := (path_values hpos.1 hpos.2 hP hmin).1 s hs
  rw [← recover_coordinates P (P.horizontalGauge 0 0) s, ← recover_coordinates C (C.horizontalGauge 0 0) s]
  rw [hp,hc]

private theorem endpoint_continuous (k : Params → ℝ) (hk : ContinuousAt k base) :
    ContinuousAt (fun p => endpoint p (k p)) base := by
  let L (p : Params) := liftFactor p.2.2.1 p.2.2.2 (k p)
  let D (p : Params) := liftBlocks p.1⁻¹ 0 p.2.1⁻¹ p.1 0 p.2.1
  have hL : ContinuousAt L base := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [L,liftFactor] <;> fun_prop
  have hD : ContinuousAt D base := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [D,liftBlocks] <;> fun_prop (disch := norm_num)
  have hT : ContinuousAt (fun p => (L p).transpose) base :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => continuousAt_pi.1 (continuousAt_pi.1 hL j) i
  exact (hL.mul hD).mul hT

theorem noncommuting_trial {g : Params → ℝ} (hg : ContinuousAt g base) (h0 : g base = 0) :
    ∀ᶠ p : Params in 𝓝 base, ∀ τ : ℝ, 0 < τ →
      ¬ Commute (SPDDistance.powerPath (endpoint p (g p)) τ) (endpoint p 1) := by
  have hbase : endpoint base (g base) = ArcLength.basePower 1 := by
    rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [endpoint,diagonalLift,ArcLength.basePower,lift,liftFactor,liftBlocks,
      Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ]
  have hn := ArcLength.base_trial_persists base (fun p => endpoint p (g p)) (fun p => endpoint p 1)
    (endpoint_continuous g hg) (endpoint_continuous _ continuousAt_const)
    1 (by norm_num) hbase (by unfold endpoint diagonalLift; norm_num)
  filter_upwards [positive_variances,hn] with p hp hN τ ht h
  exact hN ((SPDDistance.commute_power_iff (diagonalLift_posDef _ _ _ _ _ hp.1 hp.2) ht).1 h)

end
end GaussianEndpoint.NormalizedWitness
