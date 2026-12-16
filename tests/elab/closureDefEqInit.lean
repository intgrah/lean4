module

import Lean

/-! Regression tests reduced from Init lemmas that exercise closure-based conversion in tactics. -/

theorem closureAddLeMul {a : Nat} (ha : 2 ≤ a) : ∀ {b : Nat} (_ : 2 ≤ b), a + b ≤ a * b
  | 2, _ => by omega
  | b + 3, _ => by
    have := closureAddLeMul ha (Nat.le_add_left 2 b)
    rw [Nat.mul_succ]
    omega

example {p : α → Bool} {a : α} {l} (pa : p a) :
    List.filter p (a :: l) = a :: List.filter p l := by rw [List.filter, pa]

example {p : α → Bool} {a : α} {l} (pa : ¬ p a) :
    List.filter p (a :: l) = List.filter p l := by
  rw [List.filter, Bool.eq_false_of_ne_true pa]

theorem closureGetLastD : ∀ {l : List α} {a : α}, l.getLastD a ∈ a :: l
  | [], _ => .head ..
  | _ :: _, _ => .tail _ <| List.getLast_mem _

example {l : List α} {i j : Nat} {a : α} (h) :
    (l.set i a)[j]'h = if i = j then a else l[j]'(List.length_set .. ▸ h) := by
  if h : i = j then
    subst h
    simp only [List.getElem_set_self, ↓reduceIte]
  else
    simp [h]

example (f : α → β) {l : List α} {i : Nat} {h : i < (l.map f).length} :
    (l.map f)[i] = f (l[i]'(List.length_map f ▸ h)) :=
  Option.some.inj <| by
    rw [← List.getElem?_eq_getElem, List.getElem?_map, List.getElem?_eq_getElem]
    rfl

example {a : α} {l : List α} {i j : Nat} (h : i + j + 1 = (a :: l).length) :
    i + j = l.length := by
  have h' := Nat.succ.inj h
  rw [← h']

theorem closureGetElemDropLast : ∀ {xs : List α} {i : Nat} (h : i < xs.dropLast.length),
    xs.dropLast[i] = xs[i]'(Nat.lt_of_lt_of_le h (List.length_dropLast .. ▸ Nat.pred_le _))
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: _, _ + 1, h => closureGetElemDropLast (Nat.add_one_lt_add_one_iff.mp h)

example {f : α → Option β} {p : β → Bool} {l : List α} :
    List.filter p (l.filterMap f) = l.filterMap (fun x => (f x).filter p) := by
  rw [← List.filterMap_eq_filter, List.filterMap_filterMap]
  congr
  funext x
  cases f x <;> simp [Option.filter, Option.guard]
