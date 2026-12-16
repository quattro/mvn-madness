import GaussianEndpoint.Parameter
import GaussianEndpoint.GermArithmetic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The parameter and its square root as elements of the coefficient field. -/

namespace GaussianEndpoint.MeromorphicGerm
open Filter IntermediateField
open scoped Topology
noncomputable section

theorem coordinate_mem_coefficients (a : ℝ) :
    RepresentsIn (Coefficients a) (fun t => t) := by
  apply RepresentsIn.of_mem (hf := analyticAt_id)
  let t := AdjoinSimple.gen ℂ (coordinate a)
  exact mem_algebraicClosure_iff'.2 (isIntegral_algebraMap (x := t))

theorem sqrt_coordinate_mem_coefficients {a : ℝ} (ha : 0 < a) :
    RepresentsIn (Coefficients a) (fun t => Real.sqrt (2*t)) := by
  have hroot : AnalyticAt ℝ (fun t : ℝ => Real.sqrt (2*t)) a :=
    ((contDiffAt_const.mul contDiffAt_id).sqrt (show (2 : ℝ)*a ≠ 0 by positivity)).analyticAt
  apply RepresentsIn.of_mem (hf := hroot)
  apply mem_algebraicClosure_iff'.2
  apply IsIntegral.of_pow (n := 2) (by decide)
  let t := AdjoinSimple.gen ℂ (coordinate a)
  have he : ofReal _ hroot ^ 2 = algebraMap (RationalParameter a) (At a) (2*t) := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    have hp : ∀ᶠ t : ℝ in 𝓝 a, 0 < t := lt_mem_nhds ha
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with x hx
    change (Real.sqrt (2*x) : ℂ)^2 = 2 * (x : ℂ)
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 2*x by positivity)
  rw [he]
  exact isIntegral_algebraMap

end
end GaussianEndpoint.MeromorphicGerm
