module

import Lean

/-! Smart unfolding must preserve recursive calls and respect the structural recursion guard. -/

open Lean Meta

private def guarded (i j : Nat) : Nat :=
  match i, j with
  | 0, j => j
  | i + 1, j + 1 => guarded (i - 2) j
  | _ + 1, 0 => 0
termination_by structural j

run_meta do
  withLocalDeclD `j (mkConst ``Nat) fun j => do
    let lhs := mkApp2 (mkConst ``guarded) (mkNatLit 0) j
    if ← isDefEq lhs j then
      throwError "smart unfolding ignored the blocked structural argument"

example : guarded 0 3 = 3 := rfl

private def nested (i j : Nat) : Nat :=
  match i with
  | 0 => 0
  | i + 1 => 1 + match j with
    | 0 => i
    | j + 1 => nested i j
termination_by structural i

example (i j : Nat) : nested (i + 1) (j + 1) = 1 + nested i j := rfl

run_meta do
  withLocalDeclD `i (mkConst ``Nat) fun i =>
  withLocalDeclD `j (mkConst ``Nat) fun j => do
    let target ← mkFreshExprMVar (mkConst ``Nat)
    let lhs := mkApp2 (mkConst ``nested) (mkApp (mkConst ``Nat.succ) i)
      (mkApp (mkConst ``Nat.succ) j)
    unless ← isDefEq lhs (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) target) do
      throwError "nested smart match did not reduce"
    let assigned ← instantiateMVars target
    unless (assigned.find? (·.isConstOf ``nested)).isSome do
      throwError "smart unfolding expanded the residual recursive call"
    unless ← isDefEq assigned (mkApp2 (mkConst ``nested) i j) do
      throwError "nested smart match produced the wrong recursive call"
