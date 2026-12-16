module

import Lean
public meta import Lean.Util.Heartbeats

/-!
Compare a shared term under a captured environment with the same term after substitution.
The surrounding metavariable must not disable sharing of the closed comparison subproblems.
-/

open Lean Meta

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def sharedAdds (depth : Nat) (arg : Expr) : Expr := Id.run do
  let mut expr := arg
  for _ in [:depth] do
    expr := mkApp2 (mkConst ``Nat.add) expr expr
  return expr

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let depth := if bench then 16 else 12
  let rounds := if bench then 20 else 2
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let captured := mkApp (mkLambda `x .default (mkConst ``Nat) (sharedAdds depth (.bvar 0))) n
    let expanded := sharedAdds depth n
    let start ← IO.monoNanosNow
    let (_, heartbeats) ← withHeartbeats do
      for _ in [:rounds] do
        let hole ← mkFreshExprMVar (mkConst ``Nat)
        let lhs := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) captured hole
        let rhs := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) expanded n
        unless ← isDefEq lhs rhs do
          throwError "captured and instantiated arguments did not unify"
        unless (← instantiateMVars hole) == n do
          throwError "captured argument comparison did not assign the metavariable"
    if !bench && heartbeats > 10000 * rounds * (depth + 1) then
      throwError "captured argument comparison repeated shared subproblems ({heartbeats} allocations)"
    if bench then
      let elapsed := (← IO.monoNanosNow) - start
      IO.println s!"measurement: conversion {elapsed.toFloat / 1000000000.0} s"
      IO.println s!"measurement: allocations {heartbeats}"
