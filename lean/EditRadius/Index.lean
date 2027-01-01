module

public import EditRadius.Placement
public import EditRadius.Lists

@[expose] public noncomputable section

namespace EditRadius

open Finset

def initial (q n : ℕ) : Finset (Fin q) := univ.filter fun i => i.val < n

structure Descriptors (W : Word) (r : ℕ) (J : Finset Start) (ss : List Slot)
    {q : ℕ} (U A : Fin q → Word) : Prop where
  length : ss.length ≤ q
  partU : ∀ i : Fin q, i.val < ss.length →
    U i = periodAt W r J i.val (lookupSlot ss i.val)
  partA : ∀ i : Fin q, i.val < ss.length →
    A i = valueAt J i.val (lookupSlot ss i.val)

theorem initial_all (q : ℕ) : initial q q = univ := by
  ext i
  simp [initial]

theorem initial_step {q n : ℕ} (h : n < q) :
    initial q (n+1) = {⟨n,h⟩} ∪ initial q n ∧ Disjoint {⟨n,h⟩} (initial q n) := by
  constructor
  · ext i
    simp [initial, Fin.ext_iff]
    omega
  · simp [disjoint_singleton_left, initial]

theorem Descriptors.step {W : Word} {r q : ℕ} {J : Finset Start} {s : Slot} {ss : List Slot}
    {U A : Fin q → Word} (d : Descriptors W r J (s::ss) U A) :
    ∃ h : ss.length < q, U ⟨ss.length,h⟩ = periodAt W r J ss.length s ∧
      A ⟨ss.length,h⟩ = valueAt J ss.length s ∧ Descriptors W r J ss U A := by
  have h : ss.length < q := d.length
  have head : lookupSlot (s::ss) ss.length = s := by
    unfold lookupSlot
    rw [List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
    rfl
  have tail (i : Fin q) (hi : i.val < ss.length) :
      lookupSlot (s::ss) i.val = lookupSlot ss i.val := by
    unfold lookupSlot
    rw [List.reverse_cons, List.getElem?_append_left (by simpa using hi)]
  refine ⟨h, ?_, ?_, h.le, ?_, ?_⟩
  · rw [d.partU _ (Nat.lt_succ_self _)]
    exact congrArg (periodAt W r J ss.length) head
  · rw [d.partA _ (Nat.lt_succ_self _)]
    exact congrArg (valueAt J ss.length) head
  · intro i hi
    rw [d.partU i (Nat.lt_succ_of_lt hi), tail i hi]
  · intro i hi
    rw [d.partA i (Nat.lt_succ_of_lt hi), tail i hi]

theorem at_slot {q : ℕ} (e : Fin q → ℕ) {n : ℕ} (h : n < q) :
    extendCounts e n = e ⟨n,h⟩ := by
  rw [extendCounts, dite_eq_left h]

theorem full_description {I : Type} (W : Word) (r : ℕ) (z : I → List Event)
    (ss : List Slot) (J : Finset Start) :
    Descriptors W r J ss (nodeFor W r z ss J).U (nodeFor W r z ss J).A := by
  exact ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end EditRadius
