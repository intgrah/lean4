module

import Lean
public meta import Lean.Util.Heartbeats

/-! Compare ordinary multi-argument applications with a metavariable in the final argument. -/

open Lean Meta

set_option maxHeartbeats 0

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let width := 16
  let rounds := if bench then 2000 else 4
  let nat := mkConst ``Nat
  let mut type := nat
  for _ in [:width] do type := mkForall `n .default nat type
  withLocalDeclD `f type fun f => do
    let args := (Array.range width).map mkRawNatLit
    let rhs := mkAppN f args
    let start ← IO.monoNanosNow
    let (_, allocations) ← withHeartbeats do
      for _ in [:rounds] do
        let hole ← mkFreshExprMVar nat
        unless ← isDefEq (mkAppN f (args.set! (width - 1) hole)) rhs do
          throwError "multi-argument application did not unify"
        unless (← instantiateMVars hole) == args[width - 1]! do
          throwError "multi-argument application lost its assignment"
    if !bench && allocations > 40 * rounds * width then
      throwError "multi-argument comparison exceeded its allocation budget ({allocations} allocations)"
    if bench then
      let elapsed := (← IO.monoNanosNow) - start
      IO.println s!"measurement: conversion {elapsed.toFloat / 1000000000.0} s"
      IO.println s!"measurement: allocations {allocations}"
