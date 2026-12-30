module

public import StrictTransfer.Time
public import StrictTransfer.CladeDefs

@[expose] public section

namespace StrictTransfer.Proof
open Finset

variable {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k)

theorem merged (i : Fin k) (a : V) :
    jump w i a ≤ (w i).2 ↔ a ≤ (w i).1 ∨ a ≤ (w i).2 := by
  unfold jump
  split
  · rename_i h
    exact iff_of_true le_rfl (Or.inl h)
  · rename_i h
    exact ⟨Or.inr, fun h' => h'.resolve_left h⟩

theorem stable (ht : TreeOrder V) {g h : V → ℕ}
    (hg : Calendar w g) (hh : Calendar w h) {x : V} {i : Fin k}
    (lo : g x ≤ i.val) (hi : i.val < h x) (a : V) : jump w i a ≤ x ↔ a ≤ x := by
  have inc (u : V) (hu : Touch w i u) : ¬u ≤ x ∧ ¬x ≤ u := by
    have ne : ¬x ≤ u := fun e => (hi.not_ge ((hh.2.1 e).trans (hh.2.2 i u hu).1))
    exact ⟨fun e => ((hg.2.2 i u hu).2 x (lt_of_le_not_ge e ne)).not_ge lo,ne⟩
  unfold jump
  split
  · rename_i ha
    have h₁ := inc _ (Or.inl rfl)
    have h₂ := inc _ (Or.inr rfl)
    exact iff_of_false h₂.1 (fun e => (ht _ _ _ ha e).elim h₁.1 h₁.2)
  · exact Iff.rfl

theorem along (ht : TreeOrder V) {g h : V → ℕ} (hg : Calendar w g) (hh : Calendar w h)
    (x a : V) (m : ℕ) (lo : g x ≤ m) (hi : m ≤ h x) :
    location w a m ≤ x ↔ location w a (g x) ≤ x := by
  induction m, lo using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hmk : m < k := lt_of_lt_of_le hi (hh.1 x)
    rw [location, dite_eq_left hmk, stable w ht hg hh (i:=⟨m,hmk⟩) hm hi]
    exact ih (le_trans (Nat.le_succ m) hi)

variable {L : Type*} [Fintype L] (leaf : L → V)

theorem invariant (ht : TreeOrder V) {g h : V → ℕ}
    (hg : Calendar w g) (hh : Calendar w h) :
    atVertex w leaf g = atVertex w leaf h := by
  funext x
  ext t
  simp only [atVertex, mem_filter, mem_univ, true_and]
  rcases le_total (g x) (h x) with he|he
  · exact (along w ht hg hh x (leaf t) (h x) he le_rfl).symm
  · exact along w ht hh hg x (leaf t) (g x) he le_rfl

variable [Fintype V] [DecidableEq L] [DecidableLT V]

theorem recognize_iff (ht : TreeOrder V) (root : V) (goal : Finset (Finset L)) :
    Recognizes w leaf root goal ↔ Displays w leaf root goal := by
  constructor
  · rintro ⟨p,b,c⟩
    exact ⟨p,_,earliest w b,c⟩
  · rintro ⟨p,g,hg,c⟩
    have h := calendar_order w hg
    refine ⟨p,h,?_⟩
    unfold family at *
    rw [invariant w leaf ht (earliest w h) hg]
    exact c

end StrictTransfer.Proof
