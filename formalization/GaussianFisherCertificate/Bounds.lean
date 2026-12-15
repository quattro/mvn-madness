import GaussianFisherCertificate.CheckedSubdivision
import GaussianFisherCertificate.ScalarExpr

namespace GaussianFisherCertificate

open LeanCert.Core

private def rightThreshold : ℚ := 416201 / 1000

private def rightPointUpperExpr : Expr :=
  (.const rightThreshold : Expr).sub (endpointEnergyExpr 11 (.const (27 / 100)))

private def rightIntervalLowerExpr : Expr :=
  (endpointEnergyExpr 11 (.var 0)).sub (.const rightThreshold)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rightPointPositive :
    ∀ x ∈ Set.Icc ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ),
      ((0 : ℚ) : ℝ) < rightPointUpperExpr.eval (fun _ => x) := by
  check_expression rightPointUpperExpr over 0 to 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rightIntervalPositive :
    ∀ x ∈ Set.Icc ((13 / 20 : ℚ) : ℝ) ((1 : ℚ) : ℝ),
      ((0 : ℚ) : ℝ) < rightIntervalLowerExpr.eval (fun _ => x) := by
  check_expression rightIntervalLowerExpr over (13 / 20) to (1)

theorem rightLosesAtEleven :
    ∀ z ∈ Set.Icc (13 / 20 : ℝ) (1 : ℝ),
      scalarEnergy 11 (27 / 100) < scalarEnergy 11 z := by
  intro z hz
  have point : scalarEnergy 11 (27 / 100) < (rightThreshold : ℝ) := by
    apply sub_pos.mp
    have h := rightPointPositive 0 ⟨le_rfl, le_rfl⟩
    simpa only [rightPointUpperExpr, Expr.sub, Expr.eval_add, Expr.eval_neg, (eval_endpointEnergyExpr _ 11 (by norm_num)),
      Expr.eval_const, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, sub_eq_add_neg] using h
  have across : (rightThreshold : ℝ) < scalarEnergy 11 z := by
    apply sub_pos.mp
    have h := rightIntervalPositive z (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hz)
    simpa only [rightIntervalLowerExpr, Expr.sub, Expr.eval_add, Expr.eval_neg, (eval_endpointEnergyExpr _ 11 (by norm_num)),
      Expr.eval_var, Expr.eval_const, Rat.cast_ofNat, Rat.cast_zero, sub_eq_add_neg] using h
  exact point.trans across

private def leftThreshold : ℚ := 415132 / 1000

private def leftPointUpperExpr : Expr :=
  (.const leftThreshold : Expr).sub (endpointEnergyExpr 12 (.const (89 / 100)))

private def leftIntervalLowerExpr : Expr :=
  (endpointEnergyExpr 12 (.var 0)).sub (.const leftThreshold)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem leftPointPositive :
    ∀ x ∈ Set.Icc ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ),
      ((0 : ℚ) : ℝ) < leftPointUpperExpr.eval (fun _ => x) := by
  check_expression leftPointUpperExpr over 0 to 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem leftIntervalPositive :
    ∀ x ∈ Set.Icc ((0 : ℚ) : ℝ) ((13 / 20 : ℚ) : ℝ),
      ((0 : ℚ) : ℝ) < leftIntervalLowerExpr.eval (fun _ => x) := by
  check_expression leftIntervalLowerExpr over (0) to (13 / 20)

theorem leftLosesAtTwelve :
    ∀ z ∈ Set.Icc (0 : ℝ) (13 / 20 : ℝ),
      scalarEnergy 12 (89 / 100) < scalarEnergy 12 z := by
  intro z hz
  have point : scalarEnergy 12 (89 / 100) < (leftThreshold : ℝ) := by
    apply sub_pos.mp
    have h := leftPointPositive 0 ⟨le_rfl, le_rfl⟩
    simpa only [leftPointUpperExpr, Expr.sub, Expr.eval_add, Expr.eval_neg, (eval_endpointEnergyExpr _ 12 (by norm_num)),
      Expr.eval_const, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, sub_eq_add_neg] using h
  have across : (leftThreshold : ℝ) < scalarEnergy 12 z := by
    apply sub_pos.mp
    have h := leftIntervalPositive z (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hz)
    simpa only [leftIntervalLowerExpr, Expr.sub, Expr.eval_add, Expr.eval_neg, (eval_endpointEnergyExpr _ 12 (by norm_num)),
      Expr.eval_var, Expr.eval_const, Rat.cast_ofNat, Rat.cast_zero, sub_eq_add_neg] using h
  exact point.trans across

private def separatorGap : Expr :=
  (scalarEnergyExpr (.var 0) (.const (13/20))).sub (scalarEnergyExpr (.var 0) (.const (27/100)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem separatorGap_positive :
    ∀ s ∈ Set.Icc ((11 : ℚ) : ℝ) ((12 : ℚ) : ℝ),
      ((0 : ℚ) : ℝ) < separatorGap.eval (fun _ => s) := by
  check_expression separatorGap over 11 to 12

theorem separatorLoses :
    ∀ s ∈ Set.Icc (11 : ℝ) 12, scalarEnergy s (27 / 100) < scalarEnergy s (13 / 20) := by
  intro s hs
  apply sub_pos.mp
  have h := separatorGap_positive s (by simpa only [Rat.cast_ofNat] using hs)
  simpa only [separatorGap, Expr.sub, Expr.eval_add, Expr.eval_neg, eval_scalarEnergyExpr,
    Expr.eval_var, Expr.eval_const, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, sub_eq_add_neg] using h

end GaussianFisherCertificate
