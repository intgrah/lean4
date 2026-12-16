module
import Lean

/-! Test transitivity of conversion for quotients of propositions (#14977). -/

open Lean Meta

universe u v

variable {P : Prop} {r : P → P → Prop} {β : Sort v}
  (f : P → β) (h : ∀ a b, r a b → f a = f b) (q : Quot r) (p : P)

example : Prop := Quot r
example : Quot.lift f h q = Quot.lift f h (Quot.mk r p) := rfl
example : Quot.lift f h (Quot.mk r p) = f p := rfl
example : Quot.lift f h q = f p := rfl
example : Quot.lift f h q = f (Quot.ind (β := fun _ => P) id q) := rfl

example (g : P → Nat → β) (hg : ∀ a b, r a b → g a = g b) (n : Nat) :
    Quot.lift g hg q n = g p n := rfl

private def liftAt {α : Sort u} (s : α → α → Prop) (g : α → Nat)
    (hg : ∀ a b, s a b → g a = g b) (x : Quot s) :=
  Quot.lift g hg x

run_meta do
  let info ← getConstInfo ``liftAt
  for u in [Level.zero, .imax 1 .zero, 1, .param `u] do
    let value := info.value!.instantiateLevelParams info.levelParams [u]
    lambdaTelescope value fun xs e => do
      let env ← getEnv
      let lctx ← getLCtx
      let k ← ofExceptKernelException <| Kernel.whnf env lctx e
      let m ← whnf e
      unless k == m do throwError "different normal forms: {k} and {m}"
      let step ← reduceRecMatcher? e
      let x ← mkFreshExprMVar (← inferType xs[4]!)
      let pending := mkApp e.appFn! x
      if u.isAlwaysZero then
        unless k.isApp && k.appFn! == xs[2]! && k.appArg!.isAppOfArity ``Quot.ind 5 &&
            k.appArg!.appArg! == xs[4]! && step == some k do
          throwError "expected the lift function applied to a proof by induction, got {k}"
        let ty ← ofExceptKernelException <| Kernel.check env lctx k
        unless ty.isConstOf ``Nat do throwError "unexpected result type {ty}"
        let lvl ← mkFreshLevelMVar
        assignLevelMVar lvl.mvarId! u
        unless (← whnf (e.updateFn (mkConst ``Quot.lift [lvl, 1]))) == k do
          throwError "ignored the assigned source universe"
        unless (← whnf pending).getAppFn == xs[2]! do
          throwError "reduction waited for a proof"
        unless (← getStuckMVar? pending).isNone do
          throwError "reported a proof as preventing reduction"
      else
        unless k == e && step.isNone do throwError "unexpected reduction to {k}"
        unless (← getStuckMVar? pending) == some x.mvarId! do
          throwError "expected reduction to wait for the quotient"
      unless (← whnf e.appFn!) == e.appFn! &&
          (← ofExceptKernelException <| Kernel.whnf env lctx e.appFn!) == e.appFn! do
        throwError "reduced a partial application"
