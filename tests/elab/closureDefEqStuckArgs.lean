module

import Lean

/-! Structure matches must eta-expand metavariable discriminants to projections. -/

structure WrappedNat where
  value : Nat

@[irreducible] def WrappedNat.add : WrappedNat → WrappedNat → WrappedNat
  | ⟨a⟩, ⟨b⟩ => ⟨a + b⟩

theorem WrappedNat.add_eq (a b : WrappedNat) :
    WrappedNat.add a b = match a, b with | ⟨a⟩, ⟨b⟩ => ⟨a + b⟩ := by
  unfold WrappedNat.add
  rfl

instance : Add WrappedNat := ⟨WrappedNat.add⟩

example (a b : Nat) : (⟨a + b⟩ : WrappedNat) = ⟨a⟩ + ⟨b⟩ :=
  (WrappedNat.add_eq _ _).symm

@[irreducible] def WrappedNat.bump : WrappedNat → WrappedNat
  | ⟨a⟩ => ⟨a + 1⟩

theorem WrappedNat.bump_eq (a : WrappedNat) :
    WrappedNat.bump a = match a with | ⟨a⟩ => ⟨a + 1⟩ := by
  unfold WrappedNat.bump
  rfl

example (a : Nat) : (⟨a + 1⟩ : WrappedNat) = WrappedNat.bump ⟨a⟩ :=
  (WrappedNat.bump_eq _).symm
