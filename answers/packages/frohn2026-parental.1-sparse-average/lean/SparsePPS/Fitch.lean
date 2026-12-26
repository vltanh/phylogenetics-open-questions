module

public import SparsePPS.TreeDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace Belief

variable {q : ℕ}

def prob (p : Belief q) (A : Finset (Fin q)) := ∑ a ∈ A, p.val a

lemma bound (p : Belief q) (A : Finset (Fin q)) : p.prob A ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => p.nonneg a).trans_eq p.total

lemma shift (z p : Belief q) (A : Finset (Fin q)) : p.prob A - z.prob A ≤ variation z p := by
  unfold prob variation
  rw [← sum_sub_distrib]
  refine le_trans (b := ∑ a ∈ A, positive (p.val a-z.val a)) ?_ ?_
  · exact sum_le_sum fun _ _ => le_max_right _ _
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _

lemma join (z : Belief q) (l r : Tree q) :
    2 - z.prob (states l) - z.prob (states r) ≥
      (if Disjoint (states l) (states r) then 1 else 0) + 1 - z.prob (states (.fork l r)) := by
  have h : z.prob (states l ∪ states r) + z.prob (states l ∩ states r) =
      z.prob (states l) + z.prob (states r) := sum_union_inter
  rw [states]
  split
  · rename_i hd
    have he : z.prob (states l ∩ states r) = 0 := by simp [prob, disjoint_iff_inter_eq_empty.mp hd]
    linarith
  linarith [z.bound (states l ∪ states r)]

lemma potential {t : Tree q} {z : Belief q} {c : ℚ} (h : Relaxed t z c) :
    (fitch t : ℚ) + 1 - z.prob (states t) ≤ c := by
  induction h with
  | tip a => simp [states, fitch, prob, pureState]
  | @stem t p c z _ ih =>
    rw [fitch, states]
    linarith [z.shift p (states t)]
  | @fork l r p p' c c' z _ _ ih ih' =>
    rw [fitch]
    push_cast
    linarith [z.shift p (states l), z.shift p' (states r), z.join l r]

def overhead (p : Belief q) (r : Option (Fin q)) :=
  match r with
  | none => 0
  | some a => 1-p.val a

lemma no_credit (p : Belief q) (r : Option (Fin q)) : 0 ≤ p.overhead r := by
  cases r with
  | none => exact le_rfl
  | some a => exact sub_nonneg.mpr (by simpa [prob] using p.bound {a})

lemma shift_tip (z p : Belief q) (r : Option (Fin q)) :
    z.overhead r ≤ p.overhead r + variation z p := by
  cases r with
  | none => simpa [overhead, prob] using z.shift p ∅
  | some a =>
    have := z.shift p {a}
    simp [prob] at this
    unfold overhead
    linarith

lemma pair_join (p : Belief q) (l r : Tree q) :
    ((pairing (.fork l r)).1 : ℚ) + p.overhead (pairing (.fork l r)).2 ≤
      (pairing l).1 + p.overhead (pairing l).2 + ((pairing r).1 + p.overhead (pairing r).2) := by
  rw [pairing]
  cases hl : (pairing l).2 with
  | none =>
    cases hr : (pairing r).2 <;> simp [hl, hr, overhead]
    linarith
  | some a =>
    cases hr : (pairing r).2 with
    | none => simp [hl, hr, overhead]; linarith
    | some b =>
      by_cases he : a = b
      · subst b
        have h := p.no_credit (some a)
        simp [hl, hr, overhead] at h ⊢
        linarith
      have h := p.bound {a,b}
      simp [hl,hr,he,overhead,prob,sum_pair he] at h ⊢
      linarith

lemma pair_potential {t : Tree q} {z : Belief q} {c : ℚ} (h : Relaxed t z c) :
    ((pairing t).1 : ℚ) + z.overhead (pairing t).2 ≤ c := by
  induction h with
  | tip a => simp [pairing, overhead, pureState]
  | @stem t p c z _ ih =>
    rw [pairing]
    linarith [z.shift_tip p (pairing t).2]
  | @fork l r p p' c c' z _ _ ih ih' =>
    linarith [z.shift_tip p (pairing l).2, z.shift_tip p' (pairing r).2, z.pair_join l r]

end Belief

theorem relaxed_tree_bound {q : ℕ} (t : Tree q) (z : Belief q) (c : ℚ)
    (h : Relaxed t z c) : (fitch t : ℚ) ≤ c ∧ ((pairing t).1 : ℚ) ≤ c := by
  constructor
  · linarith [Belief.potential h, z.bound (states t)]
  linarith [Belief.pair_potential h, z.no_credit (pairing t).2]

theorem trace_fitch {q : ℕ} (t : Tree q) (x : Fin q) (c : ℕ) (h : Backtrack t x c) :
    x ∈ states t ∧ c = fitch t := by
  induction h with
  | tip => simp [states, fitch]
  | stem _ ih => exact ih
  | @fork l r a b x c d _ _ hx hl hr ih ih' =>
    refine ⟨hx, ?_⟩
    rw [ih.2, ih'.2, fitch]
    rw [states] at hx
    split at hx
    · rename_i hd
      rcases mem_union.mp hx with h|h
      · have hne : b ≠ x := fun he => disjoint_left.mp hd h (he ▸ ih'.1)
        simp [hd, hl h, hne]
      have hne : a ≠ x := fun he => disjoint_left.mp hd (he ▸ ih.1) h
      simp [hd, hr h, hne]
    rename_i hn
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    simp [hn, hl h₁, hr h₂]

end SparsePPS
