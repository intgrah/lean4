module
import Lean
public meta import Lean.Util.Heartbeats

/-! Compare kernel and elaborator reduction of `Quot.lift` over proofs and data (#14977). -/

open Lean Meta

private def liftAt {α : Sort u} (s : α → α → Prop) (f : α → Nat)
    (h : ∀ a b, s a b → f a = f b) (q : Quot s) :=
  Quot.lift f h q

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let rounds := if bench then 10000 else 1
  let measure (label : String) (reduce : Expr → MetaM Expr) (e : Expr) : MetaM Unit := do
    let start ← IO.monoNanosNow
    let (_, allocations) ← withHeartbeats do
      for _ in [:rounds] do
        discard <| reduce e
    let elapsed := (← IO.monoNanosNow) - start
    if bench then
      IO.println s!"measurement: {label} {elapsed.toFloat / rounds.toFloat} ns"
      IO.println s!"measurement: {label}_allocations {allocations.toFloat / rounds.toFloat}"
  let info ← getConstInfo ``liftAt
  for (source, u) in [("prop", Level.zero), ("type", 1)] do
    let value := info.value!.instantiateLevelParams info.levelParams [u]
    lambdaTelescope value fun xs e => do
      withLocalDeclD `a xs[0]! fun a => do
        let env ← getEnv
        let lctx ← getLCtx
        let kernel (t : Expr) : MetaM Expr := ofExceptKernelException (Kernel.whnf env lctx t)
        let ctor := mkApp3 (mkConst ``Quot.mk [u]) xs[0]! xs[1]! a
        let idFn := mkApp (mkConst ``id [u]) (← inferType xs[4]!)
        let mut delayed := xs[4]!
        for _ in [:16] do delayed := mkApp idFn delayed
        for (label, q) in [("variable", xs[4]!), ("constructor", ctor), ("delayed", delayed)] do
          let term := mkApp e.appFn! q
          unless (← kernel term) == (← whnf term) do throwError "disagreement on {term}"
          measure s!"kernel_{source}_{label}" kernel term
          measure s!"meta_{source}_{label}" whnf term
