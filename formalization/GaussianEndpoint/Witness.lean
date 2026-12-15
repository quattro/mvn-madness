import GaussianEndpoint.LiftGeometry
import GaussianEndpoint.Stationarity

/-! Specialization of the matrix invariants to the endpoint family used by the
real-variable analysis. -/
namespace GaussianEndpoint

theorem witness_sum (t e w : ℝ) :
    spectralSum t 2 e e w = Stationarity.spectralSum t e w := by
  unfold spectralSum spectralSumNumerator Stationarity.spectralSum
  rw [mul_comm t 2]
  ring

theorem witness_product (t e w : ℝ) :
    spectralProduct t 2 e e w = Stationarity.spectralProduct t e w := by
  unfold spectralProduct Stationarity.spectralProduct
  ring

theorem witness_matrix_invariants (t e w : ℝ) (ht : 0 < t) :
    let G := diagonalLift t 2 e e w
    G.PosDef ∧ G * exchange * G = exchange ∧
    G.trace - 1 = Stationarity.spectralProduct t e w ∧
    (Stationarity.spectralSum t e w)^2 = principalPairs G + G.trace + 1 := by
  exact ⟨diagonalLift_posDef _ _ _ _ _ ht (by norm_num),
    diagonalLift_preserves_exchange _ _ _ _ _ ht.ne' (by norm_num),
    (trace_sub_one_eq_product ..).trans (witness_product t e w),
    (witness_sum t e w) ▸ spectralSum_sq t 2 e e w ht (by norm_num)⟩

end GaussianEndpoint
