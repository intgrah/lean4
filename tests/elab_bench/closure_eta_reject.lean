module

import Lean
public meta import Lean.Util.Heartbeats

/-! Reject distinct neutral structure values without comparing their potentially expensive types. -/

open Lean Meta

private structure Cell (α : Type) where
  value : α

private axiom left (n : Nat) : Cell (Fin n)
private axiom right (n : Nat) : Cell (Fin n)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let depth := if bench then 300 else 40
  let rounds := if bench then 100 else 2
  let mut n := mkRawNatLit 0
  for _ in [:depth] do n := mkApp2 (mkConst ``Nat.add) n (mkRawNatLit 1)
  let lhs := mkApp (mkConst ``left) n
  let rhs := mkApp (mkConst ``right) (mkRawNatLit depth)
  let start ← IO.monoNanosNow
  let (_, allocations) ← withHeartbeats do
    for _ in [:rounds] do
      resetDefEqPermCaches
      if ← isDefEq lhs rhs then
        throwError "distinct neutral structure values compared equal"
  if !bench && allocations > 2000 * rounds then
    throwError "inapplicable structure eta compared the argument types ({allocations} allocations)"
  if bench then
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"measurement: conversion {elapsed.toFloat / 1000000000.0} s"
    IO.println s!"measurement: allocations {allocations}"
