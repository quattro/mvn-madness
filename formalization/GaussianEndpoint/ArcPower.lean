import GaussianEndpoint.SPDRigidity
import GaussianEndpoint.ArcLength
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Power laws and a noncommuting trial at arbitrary positive arc parameters. -/
namespace GaussianEndpoint.SPDDistance
open Matrix Filter
open scoped Topology
noncomputable section

theorem powerPath_double {G : M} (hG : G.PosDef) (t : ℝ) :
    (powerPath G t)^2 = powerPath G (2*t) := by
  have hc : ContinuousOn (fun r : ℝ => r^t) (spectrum ℝ G) := by
    intro r hr
    obtain ⟨i,rfl⟩ := hG.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hr
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hG.eigenvalues_pos i).ne')).continuousWithinAt
  unfold powerPath
  rw [← cfc_pow _ 2 G hc hG.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro r hr
  obtain ⟨i,rfl⟩ := hG.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hr
  change (hG.isHermitian.eigenvalues i ^ t)^2 = hG.isHermitian.eigenvalues i ^ (2*t)
  rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (hG.eigenvalues_pos i).le]
  norm_num [mul_comm]

theorem commute_power_iff {G H : M} (hG : G.PosDef) {t : ℝ} (ht : 0 < t) :
    Commute (powerPath G t) H ↔ Commute G H := by
  refine ⟨fun h => ?_,fun h => h.cfc_real _⟩
  have hc (k : ℝ) (hk : 0 ≤ k) : Continuous (fun r : ℝ => r^k) := Real.continuous_rpow_const hk
  have hback : cfc (fun r : ℝ => r^t⁻¹) (powerPath G t) = G := by
    unfold powerPath
    rw [← cfc_comp _ _ G hG.isHermitian.isSelfAdjoint (hc _ (inv_nonneg.mpr ht.le)).continuousOn (hc _ ht.le).continuousOn]
    calc
      _ = cfc id G := by
        apply cfc_congr
        intro r hr
        obtain ⟨i,rfl⟩ := hG.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hr
        simp only [Function.comp_apply,← Real.rpow_mul (hG.eigenvalues_pos i).le,mul_inv_cancel₀ ht.ne',Real.rpow_one,id_eq]
      _ = G := cfc_id ℝ G hG.isHermitian.isSelfAdjoint
  exact hback ▸ h.cfc_real (fun r : ℝ => r^t⁻¹)

theorem eventually_witness_noncommuting {g : (ℝ × ℝ) → ℝ} (hg : ContinuousAt g (8,0))
    (h0 : g (8,0) = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), ∀ τ : ℝ, 0 < τ →
      ¬ Commute (powerPath (diagonalLift p.1 2 p.2 p.2 (g p)) τ) (diagonalLift p.1 2 p.2 p.2 1) := by
  let D (k : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) := diagonalLift p.1 2 p.2 p.2 (k p)
  have hc (k : (ℝ × ℝ) → ℝ) (hk : ContinuousAt k (8,0)) : ContinuousAt (D k) (8,0) := by
    let L (p : ℝ × ℝ) := liftFactor p.2 p.2 (k p)
    let B (p : ℝ × ℝ) := liftBlocks p.1⁻¹ 0 (2:ℝ)⁻¹ p.1 0 2
    have hL : ContinuousAt L (8,0) := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro j
      fin_cases i <;> fin_cases j <;> simp [L,liftFactor] <;> fun_prop
    have hB : ContinuousAt B (8,0) := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro j
      fin_cases i <;> fin_cases j <;> simp [B,liftBlocks] <;> fun_prop (disch := norm_num)
    have hT : ContinuousAt (fun p => (L p).transpose) (8,0) :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => continuousAt_pi.1 (continuousAt_pi.1 hL j) i
    exact (hL.mul hB).mul hT
  let T := fun _ : ℝ × ℝ => (1:ℝ)
  have hbase : D g (8,0) = ArcLength.basePower 1 := by
    unfold D diagonalLift
    rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ArcLength.basePower,lift,liftFactor,liftBlocks,Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ]
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 0 < p.1 := continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  have hn := ArcLength.base_trial_persists (8,0) (D g) (D T) (hc g hg) (hc T continuousAt_const)
    1 (by norm_num) hbase (by unfold D T diagonalLift; norm_num)
  filter_upwards [ht,hn] with p hp hN τ htau
  exact fun h => hN ((commute_power_iff (diagonalLift_posDef _ _ _ _ _ hp (by norm_num)) htau).1 h)

end
end GaussianEndpoint.SPDDistance
