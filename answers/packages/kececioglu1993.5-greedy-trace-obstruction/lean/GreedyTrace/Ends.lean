module

public import GreedyTrace.Threshold
public import GreedyTrace.Variants

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

lemma side_subset (right : Bool) (R : Finset ℕ) : side right R ⊆ R := by
  cases right <;> exact filter_subset _ _

lemma side_mono {R C : Finset ℕ} (right : Bool) (h : C ⊆ R) : side right C ⊆ side right R := by
  cases right
  · exact early_mono h
  · exact late_mono h

lemma side_inter {R C : Finset ℕ} (right : Bool) (h : C ⊆ R) :
    side right R ∩ C = side right C := by
  cases right
  · exact early_inter h
  · ext i
    simp only [side, late, ↓reduceIte, mem_filter, mem_inter]
    exact ⟨fun t => ⟨t.2, t.1.2⟩, fun t => ⟨⟨h t.1, t.2⟩, t.1⟩⟩

lemma side_full {R C : Finset ℕ} {right : Bool} (h : C ⊆ side right R) : side right C = C := by
  rw [← side_inter right (h.trans (side_subset _ _)), inter_eq_right.mpr h]

lemma side_sdiff (right : Bool) (R C : Finset ℕ) :
    side right (R \ C) = side right R \ C := by
  ext i
  cases right <;> simp [side, early, late, and_right_comm]

lemma side_complement (right : Bool) (R : Finset ℕ) :
    R \ side right R = side (!right) R := by
  ext i
  cases right <;> simp [side, early, late] <;> grind

def flipChoice (right : Bool) (R : Finset ℕ) (c : Column) : Column :=
  if right && c.takeY then ⟨R \ c.nodes, true⟩ else c

lemma flip_valid {R : Finset ℕ} {c : Column} (right : Bool) (h : Valid ⟨R, 0⟩ c) :
    Valid ⟨R, 0⟩ (flipChoice right R c) := by
  unfold flipChoice
  split
  · exact ⟨sdiff_subset, .inr rfl, fun _ => by simp⟩
  · exact h

lemma flip_twice {R : Finset ℕ} {c : Column} (right : Bool) (h : Valid ⟨R, 0⟩ c) :
    flipChoice right R (flipChoice right R c) = c := by
  rcases c with ⟨C, b⟩
  have hc : C ⊆ R := h.1
  cases right <;> cases b <;> simp [flipChoice, hc]

lemma flipped_loss {R : Finset ℕ} {c : Column} (n : ℕ) (right : Bool)
    (h : Valid ⟨R, 0⟩ c) :
    endLoss n R right c = loss n ⟨R, 0⟩ (flipChoice right R c) := by
  rcases c with ⟨C, b⟩
  have hc : C ⊆ R := h.1
  cases right <;> cases b
  · rfl
  · rfl
  · rfl
  · have he : early R \ (R \ C) = early C := by
      rw [← early_inter hc]
      ext i
      simp only [mem_sdiff, mem_inter]
      exact ⟨fun t => ⟨t.1, by by_contra hn; exact t.2 ⟨early_subset R t.1, hn⟩⟩,
        fun t => ⟨t.1, fun h => h.2 t.2⟩⟩
    have hl : late (R \ C) = late R \ C := side_sdiff true R C
    simp only [endLoss, side, Bool.not_true, Bool.false_eq_true, ↓reduceIte, loss, flipChoice,
      Bool.and_self, lostMatches, he, hl, card_sdiff_of_subset hc, Nat.cast_sub (card_le_card hc)]
    rw [union_comm]
    ring

lemma flipped_minimum {R : Finset ℕ} {c : Column} {n : ℕ} {right : Bool}
    (hc : EndMinimum n R right c) : Minimum n ⟨R, 0⟩ (flipChoice right R c) := by
  refine ⟨flip_valid right hc.1, ?_⟩
  intro d hd
  have h := hc.2 _ (flip_valid right hd)
  rwa [flipped_loss n right hc.1, flipped_loss n right (flip_valid right hd),
    flip_twice right hd] at h

lemma end_choice {R : Finset ℕ} {n : ℕ} {d : Column}
    (h : ∀ c, Minimum n ⟨R, 0⟩ c ↔ c = d) (right : Bool) (c : Column) :
    EndMinimum n R right c ↔ c = flipChoice right R d := by
  have hd := (h d).mpr rfl
  constructor
  · intro hc
    calc
      c = flipChoice right R (flipChoice right R c) := (flip_twice right hc.1).symm
      _ = _ := congrArg _ ((h _).mp (flipped_minimum hc))
  · rintro rfl
    refine ⟨flip_valid right hd.1, ?_⟩
    intro x hx
    rw [flipped_loss _ _ (flip_valid right hd.1), flip_twice right hd.1, flipped_loss _ _ hx]
    exact hd.2 _ (flip_valid right hx)

theorem end_threshold {n k : ℕ} (hk : k + 6 ≤ n) (right : Bool) (c : Column) :
    EndMinimum n (Ico k n) right c ↔ c = singletonColumn k := by
  rw [end_choice (suffix_threshold hk)]
  simp [flipChoice, singletonColumn]

theorem end_split {n k : ℕ} (hk : k + 5 = n) (right : Bool) (c : Column) :
    EndMinimum n (Ico k n) right c ↔ c = ⟨side right (Ico k n), true⟩ := by
  rw [end_choice (five_minimum hk)]
  cases right
  · rfl
  · have h : Ico k n \ early (Ico k n) = late (Ico k n) :=
      side_complement false _
    simp [flipChoice, h, side]

lemma last_whole {n : ℕ} {R : Finset ℕ} {right : Bool} {c : Column}
    (hr : side right R = R) (hm : LastMinimum n R right c) : c = ⟨R, true⟩ := by
  have hl := hm.2 ⟨R, true⟩ (by simp [Valid])
  rcases c with ⟨C, b⟩
  have hC : C ⊆ R := hm.1.1
  let M := if b then R \ C else C
  have hs : side right C = C := side_full (by rwa [hr])
  have hprod : 0 ≤ (n : ℤ) * C.card * ((R.card : ℤ) - C.card) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (card_le_card hC))
  have hz : (∑ i ∈ M, matchWeight n i) ≤ 0 := by
    simp only [lastLoss, hr, hs, ↓reduceIte, sdiff_self, sub_self, mul_zero] at hl
    exact le_trans (le_add_of_nonneg_left hprod) hl
  have he : M = ∅ := by
    by_contra hne
    have ht := sum_weight_strict (n := n) (ne_empty_iff_nonempty.mp hne)
    have hp : 0 ≤ 3 * (n : ℤ) * M.card :=
      mul_nonneg (by positivity) (Int.natCast_nonneg _)
    exact (not_lt_of_ge hz) (lt_of_le_of_lt hp ht)
  cases b
  · have hc : C.Nonempty := by simpa using hm.1.2.1
    exact False.elim (hc.ne_empty he)
  · have hr' : R \ C = ∅ := he
    exact congrArg (fun S => Column.mk S true) (Subset.antisymm hC (sdiff_eq_empty_iff_subset.mp hr'))

lemma empty_score {n : ℕ} {q : ℤ} (hr : Run n ⟨∅, 2⟩ q) : q = 0 := by
  cases hr with
  | done => rfl
  | step _ c q hv ht =>
    have h : c.nodes = ∅ := subset_empty.mp hv.1
    simp [Valid, h] at hv

lemma last_score {n : ℕ} {R : Finset ℕ} {right : Bool} {q : ℤ} (hr : side right R = R)
    (h : LastRun n right R q) : q = jointValue n right R := by
  cases h with
  | «omit» _ C q hm ht => cases last_whole hr hm
  | take _ C q hm ht =>
    have hc : C = R := congrArg Column.nodes (last_whole hr hm)
    subst C
    rw [sdiff_self] at ht
    rw [empty_score ht, add_zero]

theorem greedy_to_ends {n : ℕ} {s : State} {q : ℤ} (h : GreedyRun n s q) :
    (s.nextY = 0 → EndRun n s.remaining q) ∧
    (s.nextY = 1 → LastRun n true s.remaining q) := by
  induction h with
  | done => simp
  | step s c q hm ht ih =>
    rcases s with ⟨R,y⟩
    rcases c with ⟨C,b⟩
    constructor
    · intro hy
      change y = 0 at hy
      subst y
      cases b
      · simpa [gain, gainedMatches, pairValue] using
          EndRun.omit R C false q hm (ih.1 rfl)
      · exact EndRun.take R C false q hm (ih.2 rfl)
    · intro hy
      change y = 1 at hy
      subst y
      cases b
      · simpa [gain, gainedMatches, pairValue] using
          LastRun.omit (n := n) (right := true) R C q hm (ih.2 rfl)
      · exact LastRun.take (n := n) (right := true) R C q hm (controlled_is_run (greedy_is_controlled ht))

end

end GreedyTrace
