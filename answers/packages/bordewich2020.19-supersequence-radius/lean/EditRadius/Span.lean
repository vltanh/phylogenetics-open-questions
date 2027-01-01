module

public import EditRadius.Slices
public import EditRadius.Scripts

@[expose] public noncomputable section

namespace EditRadius

open Finset

def part (W : Word) (i j : ℕ) (s : List Event) := write i (sl W i j) s

theorem legal_iff {i j : ℕ} {A : Finset ℕ} {s : List Event} :
    legal j A i s ↔ (∀ a ∈ s, eventOK j A i a) ∧ s.Pairwise (fun a b => advance a ≤ b.pos) := by
  sorry

theorem legal_split {i j : ℕ} {A : Finset ℕ} {s t : List Event} :
    legal j A i (s++t) ↔ legal j A i s ∧ legal j A i t ∧
      ∀ a ∈ s, ∀ b ∈ t, advance a ≤ b.pos := by
  sorry

theorem legal_restrict {i j a b : ℕ} {A : Finset ℕ} {s : List Event} (h : legal j A i s)
    (bounds : ∀ e ∈ s, a ≤ e.pos ∧ advance e ≤ b) : legal b A a s := by
  sorry

theorem legal_join {i j k : ℕ} {A : Finset ℕ} {s t : List Event} (hi : i ≤ j) (hj : j ≤ k)
    (hs : legal j A i s) (ht : legal k A j t) : legal k A i (s++t) := by
  sorry

theorem part_path {W : Word} {i j : ℕ} {A : Finset ℕ} {s : List Event}
    (hi : i ≤ j) (hj : j ≤ W.length) (hs : legal j A i s) :
    Path s.length (sl W i j) (part W i j s) := by
  sorry

theorem part_cons {W : Word} {i j : ℕ} {A : Finset ℕ} {a : Event} {s : List Event}
    (hj : j ≤ W.length) (h : legal j A i (a::s)) :
    part W i j (a::s) = sl W i a.pos ++ a.emit.toList ++ part W (advance a) j s := by
  sorry

theorem part_join {W : Word} {i j k : ℕ} {A : Finset ℕ} {s t : List Event}
    (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ W.length)
    (hs : legal j A i s) (ht : legal k A j t) :
    part W i k (s++t) = part W i j s ++ part W j k t := by
  sorry

end EditRadius
