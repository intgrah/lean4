module

import Lean
import all Init.Data.Ord.String
public meta import Lean.Meta.ExprDefEq

/-!
Tests closure-based elaborator definitional equality.
-/

open Lean Meta

private def closureIdentity (n : Nat) := n

private structure ClosurePair where
  left : Nat
  right : Nat

private structure ClosureFnPair where
  fn : Nat → Nat

private structure ClosureBinaryFnPair where
  fn : Nat → Nat → Nat

private inductive ClosureUnit where
  | unit

example (n : Nat) : (fun x => x) n = n := rfl
example : closureIdentity 0 = 0 := rfl
example (p : ClosurePair) : ClosurePair.mk p.left p.right = p := rfl
example (a b : True) : a = b := rfl
example : Nat.rec 3 (fun _ r => r + 1) 2 = 5 := rfl
example : (3 : Nat) = Nat.succ (Nat.succ (Nat.succ Nat.zero)) := rfl
example (f : Nat → Nat) : (fun x => f x) = f := rfl
example (a : Nat) : (let x := a; fun y : Nat => x + y) = (fun y => a + y) := rfl
example (a : Nat) : (let x := a; ∀ y : Fin x, y.val < x) = (∀ y : Fin a, y.val < a) := rfl
example (x : ClosureUnit) : x = .unit := rfl
example (x : ClosureUnit) : ClosureUnit.rec 7 x = 7 := rfl
example (x : Nat) : Nat.succ x = x + 1 := rfl
example (x y : Nat) : Nat.add x y = x + y := rfl
example (x y : Nat) : Nat.add x y = x + y := by simp only [Nat.add_eq]
example : Nat.gcd 0 (Nat.succ Nat.zero) = 1 := rfl
example : decide ("A" < "B") = true := rfl
example : compare "A" "B" = Ordering.lt := rfl
example (n : Nat) : n - 1 = Nat.pred n := rfl
example : ((6 : UInt8).toBitVec.toNat) = 6 := rfl
example (x : UInt8) (h6 : x = 6) (h0 : x = 0) : False := by grind
example
    (h0 : (ByteArray.mk #[1, 2, 3]).foldl (. + .) 0 (stop := 5) = 0) : False := by
  have h6 : (ByteArray.mk #[1, 2, 3]).foldl (. + .) 0 (stop := 5) = 6 := by rfl
  grind
example (x : Nat) :
    Quot.lift (fun n : Nat => n) (by intros; assumption) (Quot.mk (fun a b : Nat => a = b) x) = x := rfl
example : "ab" = String.ofList ['a', 'b'] := rfl

private def recursorProjection : Nat → Nat
  | 0 => 3
  | n + 1 => (n + 4, n).1

example : recursorProjection 2 = 5 := rfl

private def closureTailType : List Unit → Type
  | [] => Unit → Unit
  | _ :: tail => closureTailType tail

example (head : Unit) (tail : List Unit) :
    closureTailType (head :: tail) = closureTailType tail := rfl

private def mkBetaLadder (n : Nat) : Expr := Id.run do
  let nat := mkConst ``Nat
  let zero := mkNatLit 0
  let mut body := zero
  for i in [:n] do
    body := mkApp2 (mkConst ``Nat.add) (.bvar i) body
  for _ in [:n] do
    body := mkApp (mkLambda `x .default nat body) zero
  body

private def mkZeroSpine (n : Nat) : Expr := Id.run do
  let zero := mkNatLit 0
  let mut body := zero
  for _ in [:n] do
    body := mkApp2 (mkConst ``Nat.add) zero body
  body

run_meta do
  let fnType ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  withLocalDeclD `f fnType fun f => do
    let hole ← mkFreshExprMVar fnType
    let etaHole := mkLambda `x .default (mkConst ``Nat) (mkApp hole (.bvar 0))
    let lhs := mkApp3 (mkConst ``Eq [1]) fnType etaHole f
    let rhs := mkApp3 (mkConst ``Eq [1]) fnType f f
    unless ← isDefEq lhs rhs do throwError "eta-expanded argument did not unify"
    unless ← isDefEq (← instantiateMVars hole) f do
      throwError "eta-expanded argument was not assigned"

  unless ← ClosureDefEq.isDefEq (mkNatLit 2021293395) (mkNatLit 2021293395) do
    throwError "equal large natural literals were not definitionally equal"

  let n := 64
  unless ← ClosureDefEq.isDefEq (mkBetaLadder n) (mkZeroSpine n) do
    throwError "direct closure conversion failed"
  unless ← isDefEq (mkBetaLadder n) (mkZeroSpine n) do
    throwError "closure-based beta comparison failed"

  let nat := mkConst ``Nat
  let explicitFn := mkForall `x .default nat nat
  let implicitFn := mkForall `x .implicit nat nat
  let explicitMVar ← mkFreshExprMVar (mkSort 1)
  let implicitMVar ← mkFreshExprMVar (mkSort 1)
  let lhs := mkApp2 (mkConst ``Prod [1, 1]) explicitFn implicitFn
  let rhs := mkApp2 (mkConst ``Prod [1, 1]) explicitMVar implicitMVar
  unless ← isDefEq lhs rhs do
    throwError "type constructor arguments with distinct binder annotations did not unify"
  unless (← instantiateMVars explicitMVar).equal explicitFn do
    throwError "the explicit function assignment did not preserve its binder annotation"
  unless (← instantiateMVars implicitMVar).equal implicitFn do
    throwError "the implicit function assignment did not preserve its binder annotation"

  let lhs := mkLet `x nat (mkNatLit 1) <| mkLambda `y .default nat <|
    mkApp2 (mkConst ``Nat.add) (.bvar 1) (.bvar 0)
  let rhs := mkLambda `z .default nat <|
    mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (.bvar 0)
  unless ← isDefEq lhs rhs do
    throwError "closure-based let/binder comparison failed"

  let lhs := mkForall `x .default nat <| mkApp (mkConst ``Fin) <|
    mkApp (mkLambda `y .default nat (.bvar 0)) (.bvar 0)
  let rhs := mkForall `x .default nat <| mkApp (mkConst ``Fin) (.bvar 0)
  unless ← isDefEq lhs rhs do
    throwError "closure-based dependent forall comparison failed"

  let domain ← mkFreshExprMVar (mkSort 1)
  let lhs := mkLambda `x .default domain (.bvar 0)
  let rhs := mkLambda `x .default nat (.bvar 0)
  unless ← isDefEq lhs rhs do
    throwError "closure-based lambda domain inference failed"
  unless (← instantiateMVars domain) == nat do
    throwError "lambda comparison did not assign its domain metavariable"

  withLocalDeclD `x nat fun x => do
    let lhs := mkApp (mkLambda `y .default nat (.bvar 0)) x
    unless ← isDefEq lhs x do
      throwError "closure-based local neutral comparison failed"

  let pairType := mkConst ``ClosurePair
  withLocalDeclD `p pairType fun p => do
    let mvar ← mkFreshExprMVar pairType
    let lhs := .proj ``ClosurePair 0 mvar
    let rhs := .proj ``ClosurePair 0 p
    unless ← isDefEq lhs rhs do
      throwError "matching structure projections failed"
    unless (← instantiateMVars mvar) == p do
      throwError "matching structure projections did not assign their structure metavariable"

  let fnPairType := mkConst ``ClosureFnPair
  withLocalDeclD `p fnPairType fun p => do
    let mvar ← mkFreshExprMVar fnPairType
    let lhs := mkApp (.proj ``ClosureFnPair 0 mvar) (mkNatLit 0)
    let rhs := mkApp (.proj ``ClosureFnPair 0 p) (mkNatLit 0)
    unless ← isDefEq lhs rhs do
      throwError "matching applied structure projections failed"
    unless (← instantiateMVars mvar) == p do
      throwError "matching applied projections did not assign their structure metavariable"

    let mvar ← mkFreshExprMVar fnPairType
    let lhs := .proj ``ClosureFnPair 0 mvar
    let rhs := mkLambda `x .default nat <| mkApp (.proj ``ClosureFnPair 0 p) (.bvar 0)
    unless ← isDefEq lhs rhs do
      throwError "matching an eta-expanded structure projection failed"
    unless (← instantiateMVars mvar) == p do
      throwError "eta-expanded projection matching did not assign its structure metavariable"

  let binaryFnPairType := mkConst ``ClosureBinaryFnPair
  withLocalDeclD `p binaryFnPairType fun p => do
    let mvar ← mkFreshExprMVar binaryFnPairType
    let lhs := mkApp (mkConst ``ClosureBinaryFnPair.fn) mvar
    let rhs := mkLambda `x .default nat <| mkLambda `y .default nat <|
      mkApp2 (mkApp (mkConst ``ClosureBinaryFnPair.fn) p) (.bvar 1) (.bvar 0)
    unless ← isDefEq lhs rhs do
      throwError "matching an eta-expanded binary projection function failed"
    unless (← instantiateMVars mvar) == p do
      throwError "binary projection matching did not assign its structure metavariable"

  let mvar ← mkFreshExprMVar nat
  unless ← isDefEq mvar (mkNatLit 0) do
    throwError "metavariable fallback failed"
  unless (← instantiateMVars mvar) == mkNatLit 0 do
    throwError "metavariable fallback did not assign the metavariable"

  withLocalDeclD `n nat fun n => do
    let addOne ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
    let index ← mkFreshExprMVar nat
    let lhs := mkApp3 (mkConst ``Eq [1]) nat index index
    let rhs := mkApp3 (mkConst ``Eq [1]) nat addOne addOne
    unless ← isDefEq lhs rhs do
      throwError "overloaded addition indices did not unify"
    unless (← instantiateMVars index) == addOne do
      throwError "overloaded addition assignment did not preserve its source expression"

    let pred ← mkFreshExprMVar nat
    let lhs := mkApp (mkConst ``Nat.succ) pred
    let rhs := mkApp2 (mkConst ``Nat.add) n (mkNatLit 1)
    unless ← isDefEq lhs rhs do
      throwError "successor metavariable did not match addition by one"
    unless (← instantiateMVars pred) == n do
      throwError "successor matching did not assign the predecessor"

    let pred ← mkFreshExprMVar nat
    let lhs := mkApp (mkConst ``Nat.succ) pred
    let rhs ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
    unless ← withTransparency .reducible <| isDefEq lhs rhs do
      throwError "successor metavariable did not match overloaded addition by one"
    unless (← instantiateMVars pred) == n do
      throwError "overloaded successor matching did not assign the predecessor"

  let beta := mkApp (mkLambda `x .default nat (.bvar 0)) (mkNatLit 0)
  if ← withConfig (fun cfg => { cfg with beta := false }) <| isDefEq beta (mkNatLit 0) then
    throwError "closure fast path ignored the beta configuration"

  let folded := mkApp (mkConst ``closureIdentity) (mkNatLit 0)
  unless ← withTransparency .default <| ClosureDefEq.isDefEq folded (mkNatLit 0) do
    throwError "closure conversion did not unfold a definition"
  if ← withTransparency .none <| ClosureDefEq.isDefEq folded (mkNatLit 0) then
    throwError "closure conversion ignored transparency"
