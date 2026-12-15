import LeanCert.Tactic.Verification
import LeanCert.Validity.Bounds.Bridge
import LeanCert.Validity.DyadicBounds

/-!
Subdivision for strict lower bounds on rational intervals. The candidate
search uses the checked dyadic evaluator. Each accepted leaf is replayed
in kernel mode and combined by LeanCert's interval split theorem.
-/

namespace GaussianFisherCertificate

open Lean Meta Elab Tactic
open LeanCert.Validity

private def checkInterval (ast : LeanCert.Core.Expr) (bound lo hi : Rat) : Bool :=
  if ordered : lo ≤ hi then
    LeanCert.Validity.checkStrictLowerBoundDyadicChecked ast lo hi ordered bound (-40) 10
  else false

private unsafe def proveLowerBound (test : Rat → Rat → Bool) (ast bound : Lean.Expr)
    (lo hi : Rat) (fuel : Nat) : TacticM Lean.Expr := do
  let loExpr := toExpr lo
  let hiExpr := toExpr hi
  let loLeHi ← mkDecideProof (← mkAppM ``LE.le #[loExpr, hiExpr])
  let precision := toExpr (-40 : Int)
  let depth := toExpr (10 : Nat)
  let check ← mkAppM ``LeanCert.Validity.checkStrictLowerBoundDyadicChecked
    #[ast, loExpr, hiExpr, loLeHi, bound, precision, depth]
  if test lo hi then
    let cert ← mkFreshExprMVar (← mkEq check (mkConst ``Bool.true))
    let result ← LeanCert.Tactic.closeCertificateGoalTyped
      (← LeanCert.Tactic.VerificationConfig.current) cert.mvarId!
      (tacticName := "checked_subdivision")
    match result with
    | .accepted _ =>
      let nonpositive ← mkDecideProof (← mkAppM ``LE.le #[precision, toExpr (0 : Int)])
      mkAppM ``LeanCert.Validity.verify_strict_lower_bound_dyadic_checked
        #[ast, loExpr, hiExpr, loLeHi, bound, precision, depth, nonpositive, cert]
    | .failed failure => throwError (failure.message "checked_subdivision")
    | .rejected => throwError "The kernel rejected the proposed enclosure"
  else
    if fuel = 0 || lo == hi then
      throwError "No positive enclosure after subdividing to [{lo}, {hi}]"
    let mid := (lo + hi) / 2
    let midExpr := toExpr mid
    let loLeMid ← mkDecideProof (← mkAppM ``LE.le #[loExpr, midExpr])
    let midLeHi ← mkDecideProof (← mkAppM ``LE.le #[midExpr, hiExpr])
    let left ← proveLowerBound test ast bound lo mid (fuel - 1)
    let right ← proveLowerBound test ast bound mid hi (fuel - 1)
    mkAppM ``combine_strict_lower_bound_general_split
      #[ast, loExpr, midExpr, hiExpr, bound, loLeMid, midLeHi, left, right]

syntax (name := checkExpressionTac) "check_expression " term:max " over " term:max " to " term:max : tactic

@[tactic checkExpressionTac]
unsafe def elabCheckExpression : Tactic := fun stx => LeanCert.Tactic.withTrustMode (some .kernel) do
  let goal ← getMainGoal
  goal.withContext do
    let ast ← Term.elabTermEnsuringType stx[1] (mkConst ``LeanCert.Core.Expr)
    let lo ← Term.elabTermEnsuringType stx[3] (mkConst ``Rat)
    let hi ← Term.elabTermEnsuringType stx[5] (mkConst ``Rat)
    Term.synthesizeSyntheticMVarsNoPostponing
    let ast ← instantiateMVars ast
    let lower ← evalExpr Rat (mkConst ``Rat) (← instantiateMVars lo)
    let upper ← evalExpr Rat (mkConst ``Rat) (← instantiateMVars hi)
    let bound := toExpr (0 : Rat)
    let checker ← mkAppM ``checkInterval #[ast, bound]
    let test ← evalExpr (Rat → Rat → Bool) (← inferType checker) checker
    let proof ← proveLowerBound test ast bound lower upper 18
    closeMainGoal ``checkExpressionTac proof

end GaussianFisherCertificate
