module

import Lean
import Lean.Meta.ClosureDefEq

/-! Cached argument signatures must respect universes, proof arguments, and dependent arity. -/

open Lean Meta

private def indexedFnType : Bool → Type
  | true => Nat → Nat
  | false => Nat

private axiom indexedFn : (b : Bool) → indexedFnType b

run_meta do
  for _ in [:3] do
    let hole ← mkFreshExprMVar (mkConst ``Nat)
    let fn := mkApp (mkConst ``indexedFn) (mkConst ``Bool.true)
    unless ← isDefEq (mkApp fn hole) (mkApp fn (mkNatLit 3)) do
      throwError "dependent function arity did not unify"
    unless ← isDefEq (← instantiateMVars hole) (mkNatLit 3) do
      throwError "dependent function argument was not assigned"

    let hole ← mkFreshExprMVar (mkConst ``Nat)
    let lhs := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) hole (mkNatLit 4)
    let rhs := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 3) (mkNatLit 4)
    unless ← isDefEq lhs rhs do throwError "non-proof arguments did not unify"
    let wrong := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 4) (mkNatLit 4)
    if ← isDefEq rhs wrong then throwError "non-proof arguments were ignored"

  withLocalDeclD `p (mkSort 0) fun p =>
  withLocalDeclD `a p fun a =>
  withLocalDeclD `b p fun b => do
    let lhs := mkApp3 (mkConst ``Eq [0]) p a a
    let rhs := mkApp3 (mkConst ``Eq [0]) p b b
    unless ← isDefEq lhs rhs do throwError "proof arguments were not ignored"

example (α : Sort u) (a b : α) : (fun x => x) (a = b) = (a = b) := rfl
example (p : Prop) (a b : p) : (a = a) = (b = b) := rfl
example (f : (n : Nat) → Fin (n + 1)) (n : Nat) : f n = f ((fun x => x) n) := rfl

private axiom scheduledFn (idx : Nat) (F : outParam (Nat → Type)) (x : F idx)
  (G : outParam (Nat → Type)) (y : G idx) (n : Nat) : Nat

run_meta do
  let nat := mkConst ``Nat
  let familyType := mkForall `n .default nat (mkSort 1)
  let family := mkLambda `n .default nat nat
  let checkSchedule (fn : Expr) : MetaM Unit := do
    let f ← mkFreshExprMVar familyType
    let x ← mkFreshExprMVar (mkApp f (mkRawNatLit 0))
    let g ← mkFreshExprMVar familyType
    let y ← mkFreshExprMVar (mkApp g (mkRawNatLit 0))
    let n ← mkFreshExprMVar nat
    let order ← IO.mkRef (#[] : Array MVarId)
    let lhs := mkAppN fn #[mkRawNatLit 0, f, x, g, y, n]
    let rhs := mkAppN fn #[mkRawNatLit 0, family, mkRawNatLit 1, family,
      mkRawNatLit 2, mkRawNatLit 3]
    let callbacks : ClosureDefEq.Callbacks := {
      assign := fun lhs rhs => do
        let .mvar id := lhs | return false
        order.modify (·.push id)
        id.assign rhs
        return true
    }
    unless ← ClosureDefEq.isDefEqCore callbacks lhs rhs do
      throwError "higher-order output parameters did not unify"
    unless (← order.get) == #[n.mvarId!, f.mvarId!, x.mvarId!, g.mvarId!, y.mvarId!] do
      throwError "higher-order output parameters were assigned out of order"
    unless (← instantiateMVars lhs) == rhs do
      throwError "argument scheduling lost an assignment"
  let fn := mkConst ``scheduledFn
  for _ in [:2] do checkSchedule fn
  withLocalDeclD `fn (← inferType fn) checkSchedule
