import GaussianEndpoint.SPDRigidity
import GaussianEndpoint.ArcLength
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Power laws and commutation for the lifted minimizing path. -/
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

end
end GaussianEndpoint.SPDDistance
