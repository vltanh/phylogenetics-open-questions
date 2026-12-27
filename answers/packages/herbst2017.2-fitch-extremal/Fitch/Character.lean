import Mathlib.Data.Finset.Card
import Fitch.Profile

namespace Fitch

/-- A leaf characterization of a complete binary tree of exact height h. -/
inductive Character (α : Type*) : Nat → Type _
  | leaf (label : α) : Character α 0
  | fork {h : Nat} (l r : Character α h) : Character α (h+1)

variable {α : Type*} [DecidableEq α]

def merge (s t : Finset α) := if (s ∩ t).Nonempty then s ∩ t else s ∪ t

def states : {h : Nat} → Character α h → Finset α
  | _, .leaf b => {b}
  | _, .fork l r => merge (states l) (states r)

def copies (a : α) : {h : Nat} → Character α h → Nat
  | _, .leaf b => if a = b then 1 else 0
  | _, .fork l r => copies a l + copies a r

def valid (u : Finset α) : {h : Nat} → Character α h → Prop
  | _, .leaf b => b ∈ u
  | _, .fork l r => valid u l ∧ valid u r

theorem states_nonempty {h : Nat} (t : Character α h) : (states t).Nonempty := by
  induction t with
  | leaf => simp [states]
  | fork l r hl _ =>
    simp only [states, merge]; split
    · assumption
    · exact hl.mono Finset.subset_union_left

theorem states_subset {u : Finset α} {h : Nat} (t : Character α h) (hv : valid u t) :
    states t ⊆ u := by
  induction t with
  | leaf => simpa [states, valid] using hv
  | fork l r hl hr =>
    simp only [states, merge]; split
    · exact Finset.inter_subset_left.trans (hl hv.1)
    · exact Finset.union_subset (hl hv.1) (hr hv.2)

theorem copies_pos {h : Nat} {a : α} (t : Character α h) (ha : a ∈ states t) :
    0 < copies a t := by
  induction t with
  | leaf b =>
    have e : a = b := by simpa [states] using ha
    simp [copies, e]
  | fork l r hl hr =>
    simp only [states, merge] at ha
    simp only [copies]
    split at ha
    · have := hl (Finset.mem_inter.mp ha).1; omega
    · rcases Finset.mem_union.mp ha with ha | ha
      · have := hl ha; omega
      · have := hr ha; omega

/-- Every actual character satisfies the cardinality-sensitive lower bound. -/
theorem profile_lower {p : Nat} (hp : 2 ≤ p) {u : Finset α} (hu : u.card = 2*p-1)
    {a : α} {h : Nat} (t : Character α h) (hv : valid u t) (ha : a ∈ states t) :
    profile p (h+1-(states t).card) ≤ p * copies a t := by
  have hp0 : 0 < p := by omega
  induction t with
  | leaf b =>
    have hab : a = b := by simpa [states] using ha
    simp [states, copies, hab, profile_zero]
  | @fork h l r hl hr =>
    simp only [states, merge] at ha ⊢
    simp only [copies, Nat.mul_add]
    have eqc := Finset.card_union_add_card_inter (states l) (states r)
    by_cases hi : (states l ∩ states r).Nonempty
    · simp only [if_pos hi] at ha ⊢
      obtain ⟨al, ar⟩ := Finset.mem_inter.mp ha
      have L := hl hv.1 al
      have R := hr hv.2 ar
      have bound := Finset.card_le_card (Finset.union_subset (states_subset l hv.1)
        (states_subset r hv.2))
      let s := (states l ∩ states r).card
      have hs : 0 < s := Finset.card_pos.mpr hi
      change profile p (h+1+1-s) ≤ _
      by_cases small : h+1+1-s ≤ p
      · have hm := profile_mono hp0 small
        have e : profile p p = 2*p := by simpa [profile_zero] using profile_shift hp0 0
        have ll := Nat.mul_le_mul_left p (show 1 ≤ copies a l from copies_pos l al)
        have rr := Nat.mul_le_mul_left p (show 1 ≤ copies a r from copies_pos r ar)
        simp only [Nat.mul_one] at ll rr
        omega
      · let m := h+1+1-s-p
        have H := profile_midpoint hp0 (x := h+1-(states l).card)
          (y := h+1-(states r).card) (m := m) (by dsimp [m,s] at *; omega)
        have e : m+p = h+1+1-s := by dsimp [m]; omega
        rw [← e, profile_shift hp0]; omega
    · simp only [if_neg hi] at ha ⊢
      have he : states l ∩ states r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
      rw [he, Finset.card_empty] at eqc
      rcases Finset.mem_union.mp ha with al | ar
      · have := (states_nonempty r).card_pos
        have L := hl hv.1 al
        have H := profile_mono hp0 (show h+1+1-(states l ∪ states r).card ≤
          h+1-(states l).card by omega)
        omega
      · have := (states_nonempty l).card_pos
        have R := hr hv.2 ar
        have H := profile_mono hp0 (show h+1+1-(states l ∪ states r).card ≤
          h+1-(states r).card by omega)
        omega

end Fitch
