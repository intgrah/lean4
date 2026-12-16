module

import Lean

/-!
Benchmarks elaborator definitional equality on a ladder of beta closures whose body reads every
binder.
-/

open Lean Meta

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

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let n := if bench then 4000 else 100
  unless ← isDefEq (mkBetaLadder n) (mkZeroSpine n) do
    throwError "beta ladder is not definitionally equal to its instantiated spine"
