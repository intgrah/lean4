module

import Lean

/-!
Compare applications with shared, large arguments and a metavariable in a different argument.
Inspecting the argument schedule must not eagerly expand the shared argument.
-/

open Lean Meta

set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let depth := if bench then 18 else 10
  let rounds := if bench then 100 else 4
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let mut shared := n
    for _ in [:depth] do
      shared := mkApp2 (mkConst ``Nat.add) shared shared
    for _ in [:rounds] do
      let hole ← mkFreshExprMVar (mkConst ``Nat)
      let lhs := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) shared hole
      let rhs := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) shared n
      unless ← isDefEq lhs rhs do
        throwError "application arguments did not unify"
      unless (← instantiateMVars hole) == n do
        throwError "argument comparison did not assign the metavariable"
