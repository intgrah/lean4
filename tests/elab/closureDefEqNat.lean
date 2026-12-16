module

import Lean
public meta import Lean.Util.Heartbeats

/-! Symbolic natural-number recursion must not duplicate captured closure environments. -/

open Lean Meta

set_option maxHeartbeats 10000 in
theorem closureAddAssoc : ∀ (n m k : Nat), (n + m) + k = n + (m + k)
  | _, _, 0 => rfl
  | n, m, Nat.succ k => congrArg Nat.succ (closureAddAssoc n m k)

run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n =>
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let target ← mkFreshExprMVar (mkConst ``Nat)
    let lhs := mkApp2 (mkConst ``Nat.add) n (mkApp (mkConst ``Nat.succ) k)
    let rhs := mkApp (mkConst ``Nat.succ) target
    let (result, heartbeats) ← withHeartbeats <| isDefEq lhs rhs
    unless result do throwError "symbolic successor conversion failed"
    if heartbeats / 1000 > 100 then
      throwError "symbolic successor conversion duplicated its closures"
    unless ← isDefEq target (mkApp2 (mkConst ``Nat.add) n k) do
      throwError "symbolic successor conversion assigned the wrong predecessor"

run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let target ← mkFreshExprMVar (mkConst ``Nat)
    unless ← isDefEq (mkApp2 (mkConst ``Nat.add) n (mkNatLit 3))
        (mkApp (mkConst ``Nat.succ) target) do
      throwError "natural offset conversion failed"
    let assigned ← instantiateMVars target
    unless assigned.isAppOf ``Nat.add || assigned.isAppOf ``HAdd.hAdd do
      throwError "natural offset assignment did not preserve the residual addition"
    unless ← isDefEq assigned (mkApp2 (mkConst ``Nat.add) n (mkNatLit 2)) do
      throwError "natural offset assignment had the wrong value"

example :
    (let a := 3
     let _unused := 17
     let c := 5
     fun n : Nat => a + n + c) = (fun n => 3 + n + 5) := rfl

example :
    (let a := 3
     let _unused := 17
     ∀ i : Fin a, i.val < a) = (∀ i : Fin 3, i.val < 3) := rfl
