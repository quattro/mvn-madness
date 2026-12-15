import GaussianEndpoint.RatioRecovery
import GaussianEndpoint.SpectralEnergy

/-! The polynomial identity for the stationary logarithm ratio on the actual
Gaussian fiber. The larger and smaller roots are those of the matrix lift. -/
namespace GaussianEndpoint.RatioRecovery
open Stationarity Distance SpectralEnergy Filter
open scoped Topology
noncomputable section

theorem ratio_identity_at_critical {t e w : ℝ} (ht : 2 < t) (he : e ≠ 0)
    (hy : 2 < lowRoot t e w) (hxy : lowRoot t e w < highRoot t e w)
    (hc : deriv (energy t e) w = 0) :
    let j := sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ w
    let R := algebraicRatio t e w
    total j = (R+R⁻¹)^2 * product j := by
  let j := sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ w
  let x := highRoot t e w
  let y := lowRoot t e w
  let r := algebraicRatio t e w
  have hr : r ≠ 0 := by
    intro h
    have eqn := critical_ratio ht he hy hxy hc
    change spectralLog x = r * spectralLog y at eqn
    rw [h, zero_mul] at eqn
    exact (spectralLog_pos (hy.trans hxy)).ne' eqn
  obtain ⟨hs,hp⟩ := actual_invariants t e w
  obtain ⟨sx,px⟩ := witness_roots hxy
  have sj : j.S = x+y := hs.trans ((witness_sum t e w).trans sx.symm)
  have pj : j.P = x*y := hp.trans ((witness_product t e w).trans px.symm)
  apply symmetric_ratio j x y r sj pj hr
  have s : j.Sw = sumSlope t w := by simp [j,sliceJet,sumSlope,div_eq_mul_inv]
  have p : j.Pw = productSlope t e w := by simp [j,sliceJet,productSlope]
  rw [s,p]
  have hxg : 0 < x^2-4 := by have : 2<x := hy.trans hxy; nlinarith
  have hyg : 0 < y^2-4 := by change 2 < y at hy; nlinarith
  let A := Real.sqrt (x^2-4)
  let B := Real.sqrt (y^2-4)
  have hA : A ≠ 0 := (Real.sqrt_pos.mpr hxg).ne'
  have hB : B ≠ 0 := (Real.sqrt_pos.mpr hyg).ne'
  have hgap : x-y ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have re : r = (-(((productSlope t e w-y*sumSlope t w)/(x-y))/B)) /
      (((x*sumSlope t w-productSlope t e w)/(x-y))/A) := rfl
  have den : x*sumSlope t w-productSlope t e w ≠ 0 := by
    intro h
    exact hr (by simp [re,h])
  have hdiv : (x*sumSlope t w-productSlope t e w)/(x-y)/A ≠ 0 :=
    div_ne_zero (div_ne_zero den hgap) hA
  have rel := (eq_div_iff hdiv).mp re
  field_simp [hA,hB,hgap] at rel
  have cross : r * ((x*sumSlope t w-productSlope t e w)*B) = (y*sumSlope t w-productSlope t e w)*A := by
    linear_combination rel
  rw [← Real.sq_sqrt hxg.le, ← Real.sq_sqrt hyg.le]
  change _ * A^2 = r^2 * (_ * B^2)
  linear_combination (norm := ring) -congrArg (fun z : ℝ => z^2) cross

end
end GaussianEndpoint.RatioRecovery
