module

import Lean
public meta import Lean.Meta.ClosureDefEq

/-! Pending instances must be synthesized when closure reduction reaches recursors or projections. -/

open Lean Meta Elab Term

private class PendingParent (α : Type) where
  value : α

private class PendingChild (α : Type) extends PendingParent α where
  tag : Bool

private instance : PendingChild Nat where
  value := 7
  tag := true

run_elab do
  let type ← mkFreshExprMVar (mkSort 1)
  let inst ← mkInstMVar (mkApp (mkConst ``PendingChild) type)
  type.mvarId!.assign (mkConst ``Nat)
  let value := mkProj ``PendingParent 0 (mkProj ``PendingChild 0 inst)
  unless ← ClosureDefEq.isDefEqCore { assign := fun _ _ => return false } value (mkRawNatLit 7) do
    throwError "projected pending instance required a failure callback to reduce"
  unless ← inst.mvarId!.isAssigned do
    throwError "projected pending instance was not synthesized"

run_elab do
  for (stx, expected) in [(← `(0 < UInt8.size), true), (← `((2 : Nat) < 1), false)] do
    for reverse in [false, true] do
      let prop ← elabTerm stx (some (mkSort .zero))
      let p ← mkFreshExprMVar (mkSort .zero)
      let inst ← mkInstMVar (mkApp (mkConst ``Decidable) p)
      p.mvarId!.assign prop
      let e := mkApp2 (mkConst ``Decidable.decide) p inst
      let result := Lean.mkConst (if expected then ``Bool.true else ``Bool.false)
      let other := Lean.mkConst (if expected then ``Bool.false else ``Bool.true)
      if ← isDefEq e other then
        throwError "pending decidable instance produced the wrong boolean"
      if ← inst.mvarId!.isAssigned then
        throwError "failed conversion retained its pending instance assignment"
      unless ← if reverse then isDefEq result e else isDefEq e result do
        throwError "conversion did not synthesize the pending decidable instance (expected {expected}, reverse {reverse})"
      unless ← inst.mvarId!.isAssigned do
        throwError "successful conversion did not retain its instance assignment"

run_elab do
  let prop ← elabTerm (← `(0 < UInt8.size)) (some (mkSort .zero))
  let inst ← mkFreshExprMVar (mkApp (mkConst ``Decidable) prop) .syntheticOpaque
  let e := mkApp2 (mkConst ``Decidable.decide) prop inst
  if ← isDefEq e (mkConst ``Bool.true) then
    throwError "conversion synthesized a synthetic opaque metavariable"
  if ← inst.mvarId!.isAssigned then
    throwError "conversion assigned a synthetic opaque metavariable"
