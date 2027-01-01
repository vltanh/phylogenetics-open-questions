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
  sorry

theorem initial_step {q n : ℕ} (h : n < q) :
    initial q (n+1) = {⟨n,h⟩} ∪ initial q n ∧ Disjoint {⟨n,h⟩} (initial q n) := by
  sorry

theorem Descriptors.step {W : Word} {r q : ℕ} {J : Finset Start} {s : Slot} {ss : List Slot}
    {U A : Fin q → Word} (d : Descriptors W r J (s::ss) U A) :
    ∃ h : ss.length < q, U ⟨ss.length,h⟩ = periodAt W r J ss.length s ∧
      A ⟨ss.length,h⟩ = valueAt J ss.length s ∧ Descriptors W r J ss U A := by
  sorry

theorem at_slot {q : ℕ} (e : Fin q → ℕ) {n : ℕ} (h : n < q) :
    extendCounts e n = e ⟨n,h⟩ := by
  sorry

theorem full_description {I : Type} (W : Word) (r : ℕ) (z : I → List Event)
    (ss : List Slot) (J : Finset Start) :
    Descriptors W r J ss (nodeFor W r z ss J).U (nodeFor W r z ss J).A := by
  sorry

end EditRadius
