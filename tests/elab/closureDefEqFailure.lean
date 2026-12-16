module

import Lean
public meta import Lean.Meta.ExprDefEq
public meta import Lean.Meta.ClosureDefEq

/-!
Failure callbacks must retain unevaluated arguments when handing closure values back to unification.
Failed syntactic assignments must leave reducible equations to closure conversion.
Projected functions must unify through every argument in their application spine.
-/

open Lean Meta

private axiom failureLeft : (Nat → Nat) → Nat
private axiom failureRight : (Nat → Nat) → Nat

run_meta do
  let nat := mkConst ``Nat
  let identity := mkLambda `x .default nat (.bvar 0)
  let arg := mkLambda `n .default nat (mkApp identity (.bvar 0))
  let lhs := mkApp (mkConst ``failureLeft) arg
  let rhs := mkApp (mkConst ``failureRight) arg
  let callbacks : ClosureDefEq.Callbacks := {
    assign := fun _ _ => return false
    onFailure := some fun a b => return a == lhs && b == rhs
  }
  unless ← ClosureDefEq.isDefEqCore callbacks lhs rhs do
    throwError "failure callback evaluated an argument instead of preserving its syntax"

private structure Carrier where
  type : Type
  fn : type → type

private def identityCarrier (α : Type) : Carrier := ⟨α, id⟩

run_meta do
  let a ← mkFreshExprMVar (mkSort 1)
  let carrier ← mkFreshExprMVar (mkConst ``Carrier)
  unless ← isDefEq carrier (mkApp (mkConst ``identityCarrier) a) do
    throwError "carrier assignment failed"
  let lhs := mkApp (mkConst ``Carrier.type) carrier
  unless ← isDefEq lhs a do
    throwError "failed occurs check prevented closure conversion"
  withNewMCtxDepth do
    unless ← isDefEq (mkApp (mkConst ``Carrier.type)
        (mkApp (mkConst ``identityCarrier) a)) a do
      throwError "read-only metavariable prevented closure conversion"
  if ← a.mvarId!.isAssigned then
    throwError "projection comparison unnecessarily assigned its carrier"

private class BinaryProjection (α : Type) where
  fn : α → α → α
  tag : Bool

run_meta do
  withLocalDeclD `p (mkApp (mkConst ``BinaryProjection) (mkConst ``Nat)) fun p => do
    for reverse in [false, true] do
      let type ← mkFreshExprMVar (mkSort 1)
      let fn ← mkFreshExprMVar (mkApp (mkConst ``BinaryProjection) type)
      let a ← mkFreshExprMVar type
      let b ← mkFreshExprMVar type
      let lhs := mkApp2 (mkProj ``BinaryProjection 0 fn) a b
      let rhs := mkApp2 (mkProj ``BinaryProjection 0 p) (mkRawNatLit 1) (mkRawNatLit 2)
      unless ← if reverse then isDefEq rhs lhs else isDefEq lhs rhs do
        throwError "binary projected function did not unify"
      unless (← instantiateMVars fn) == p &&
          (← instantiateMVars a) == mkRawNatLit 1 && (← instantiateMVars b) == mkRawNatLit 2 do
        throwError "binary projected function lost its assignments"
