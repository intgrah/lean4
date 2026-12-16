module

import Lean
public meta import Lean.Util.Heartbeats

/-! Closed proof arguments should be skipped using the constant's argument signature. -/

open Lean Meta

private axiom tag (h : (0 : Nat) = 0) : Nat

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let depth := if bench then 300 else 40
  let rounds := if bench then 100 else 2
  let nat := mkConst ``Nat
  let mut zero := mkRawNatLit 0
  for _ in [:depth] do zero := mkApp2 (mkConst ``Nat.add) zero (mkRawNatLit 0)
  let lhs := mkApp (mkConst ``tag) (mkApp2 (mkConst ``Eq.refl [1]) nat zero)
  let rhs := mkApp (mkConst ``tag) (mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 0))
  let start ← IO.monoNanosNow
  let (_, allocations) ← withHeartbeats do
    for _ in [:rounds] do
      resetDefEqPermCaches
      unless ← isDefEq lhs rhs do throwError "closed proof arguments were distinguished"
  if !bench && allocations > 2000 * rounds then
    throwError "closed proof arguments were evaluated ({allocations} allocations)"
  if bench then
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"measurement: conversion {elapsed.toFloat / 1000000000.0} s"
    IO.println s!"measurement: allocations {allocations}"
