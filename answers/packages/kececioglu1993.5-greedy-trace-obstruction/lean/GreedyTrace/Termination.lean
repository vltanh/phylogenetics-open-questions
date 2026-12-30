module

public import GreedyTrace.Prefix

@[expose] public section
namespace GreedyTrace

open Finset

def remainingSize (s : State) : ℕ := s.remaining.card + (2 - s.nextY)

lemma valid_decreases {s : State} {c : Column} (hy : s.nextY ≤ 2) (hv : Valid s c) :
    remainingSize (after s c) < remainingSize s := by
  rcases c with ⟨C, b⟩
  have hc : (s.remaining \ C).card + C.card = s.remaining.card :=
    card_sdiff_add_card_eq_card hv.1
  cases b with
  | false =>
    have hpos : 0 < C.card := card_pos.mpr (by simpa using hv.2.1)
    simp only [remainingSize, after, Bool.false_eq_true, ↓reduceIte, add_zero]
    omega
  | true =>
    have hy' : s.nextY < 2 := hv.2.2 rfl
    simp only [remainingSize, after, ↓reduceIte]
    omega

lemma after_y_le_two {s : State} {c : Column} (hy : s.nextY ≤ 2) (hv : Valid s c) :
    (after s c).nextY ≤ 2 := by
  rcases c with ⟨C, b⟩
  cases b with
  | false => simpa [after] using hy
  | true =>
    have h := hv.2.2 rfl
    simp only [after, ↓reduceIte]
    omega

lemma minimum_exists (n : ℕ) (s : State) (_hy : s.nextY ≤ 2)
    (hlive : s.remaining.Nonempty ∨ s.nextY < 2) : ∃ c, Minimum n s c := by
  classical
  let S : Finset Column :=
    ((s.remaining.powerset.product (univ : Finset Bool)).image
      (fun p : Finset ℕ × Bool => (⟨p.1, p.2⟩ : Column))).filter (Valid s)
  have hmem : ∀ c : Column, c ∈ S ↔ Valid s c := by
    intro c
    constructor
    · intro h
      exact (mem_filter.mp h).2
    · intro hv
      apply mem_filter.mpr
      refine ⟨?_, hv⟩
      apply mem_image.mpr
      refine ⟨(c.nodes, c.takeY), ?_, ?_⟩
      · simp [mem_powerset, hv.1]
      · cases c
        rfl
  have hne : S.Nonempty := by
    rcases hlive with hr | hy'
    · obtain ⟨i, hi⟩ := hr
      refine ⟨singletonColumn i, (hmem _).mpr ?_⟩
      simp [Valid, singletonColumn, hi]
    · refine ⟨⟨∅, true⟩, (hmem _).mpr ?_⟩
      simp [Valid, hy']
  obtain ⟨c, hc, hmin⟩ := S.exists_min_image (fun c => loss n s c) hne
  exact ⟨c, (hmem c).mp hc, fun d hd => hmin d ((hmem d).mpr hd)⟩

theorem greedy_exists (n : ℕ) (s : State) (hy : s.nextY ≤ 2) :
    ∃ q : ℤ, GreedyRun n s q := by
  have aux : ∀ m : ℕ, ∀ s : State, remainingSize s = m → s.nextY ≤ 2 →
      ∃ q : ℤ, GreedyRun n s q := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s hm hs
      by_cases hdone : s.remaining = ∅ ∧ s.nextY = 2
      · have heq : s = ⟨∅, 2⟩ := by
          rcases s with ⟨R, y⟩
          simp only [State.mk.injEq] at *
          exact hdone
        refine ⟨0, ?_⟩
        simpa only [heq] using (GreedyRun.done (n := n))
      · have hlive : s.remaining.Nonempty ∨ s.nextY < 2 := by
          by_cases hR : s.remaining = ∅
          · right
            have hne : s.nextY ≠ 2 := fun h => hdone ⟨hR, h⟩
            omega
          · exact Or.inl (ne_empty_iff_nonempty.mp hR)
        obtain ⟨c, hc⟩ := minimum_exists n s hs hlive
        have hdec : remainingSize (after s c) < m := by
          rw [← hm]
          exact valid_decreases hs hc.1
        obtain ⟨q, hq⟩ := ih (remainingSize (after s c)) hdec (after s c) rfl
          (after_y_le_two hs hc.1)
        exact ⟨gain n s c + q, GreedyRun.step s c q hc hq⟩
  exact aux (remainingSize s) s rfl hy

theorem initial_greedy_exists (n : ℕ) : ∃ q : ℤ, GreedyRun n (initial n) q :=
  greedy_exists n (initial n) (by simp [initial, suffix])

end GreedyTrace
