module

public import GapShapes.Counting

@[expose] public section

namespace GapShapes

theorem mem_anchors {k j : ℕ} {last : Fin k → ℕ} :
    j ∈ anchors last ↔ j ≠ 0 ∧ ∃ u, last u = j := by
  simp [anchors]

/-- Even an arbitrarily short prefix has at most one anchor per column. -/
theorem anchor_prefix_bound {k : ℕ} (last : Fin k → ℕ) (N : ℕ)
    (hN : ∀ u, last u ≤ N) : (anchors last).card ≤ N := by
  have hs : anchors last ⊆ Finset.Icc 1 N := by
    intro j hj
    rcases mem_anchors.mp hj with ⟨hj0, u, hu⟩
    have hb := hN u
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    (anchors last).card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hs
    _ = N := by rw [Nat.card_Icc]; omega

/-- Canonical block states are counted from arbitrary actual last-letter indices. -/
theorem raw_count_last {k l : ℕ} (a : Fin k → ℕ) (b : Fin l → ℕ)
    (M N : ℕ) (ha : ∀ u, a u ≤ M) (hb : ∀ v, b v ≤ N) :
    (mergeWords (anchorMask a M) (anchorMask b N)).card = stateCount a b := by
  rw [raw_shape_count, ones_anchorMask a M ha, ones_anchorMask b N hb]
  rfl

/-- A suffix of `L` columns contains at most `L` distinct recent anchors;
each older positive anchor belongs to at least one missing row. -/
theorem anchor_window_bound {k : ℕ} (last : Fin k → ℕ) (N L : ℕ)
    (hL : L ≤ N) (hN : ∀ u, last u ≤ N) :
    (anchors last).card ≤ L + (missing last N L).card := by
  have hs : anchors last ⊆ Finset.Icc (N - L + 1) N ∪
      (missing last N L).image last := by
    intro j hj
    rcases mem_anchors.mp hj with ⟨_, u, hu⟩
    by_cases hold : j ≤ N - L
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨u, by simp [missing, hu, hold], hu⟩
    · apply Finset.mem_union_left
      exact Finset.mem_Icc.mpr ⟨by omega, by have := hN u; omega⟩
  calc
    (anchors last).card ≤ (Finset.Icc (N - L + 1) N ∪
        (missing last N L).image last).card := Finset.card_le_card hs
    _ ≤ (Finset.Icc (N - L + 1) N).card +
        ((missing last N L).image last).card := Finset.card_union_le _ _
    _ ≤ L + (missing last N L).card := by
      have hi : (Finset.Icc (N - L + 1) N).card = L := by
        rw [Nat.card_Icc]
        omega
      rw [hi]
      exact Nat.add_le_add_left Finset.card_image_le _

/-- A bound on trailing runs suffices; it need not hold for earlier gaps. -/
theorem anchor_gap_bound {k : ℕ} (last : Fin k → ℕ) (N G : ℕ)
    (hN : ∀ u, last u ≤ N) (hG : ∀ u, last u ≠ 0 → N - last u ≤ G) :
    (anchors last).card ≤ G + 1 := by
  have hs : anchors last ⊆ Finset.Icc (N - G) N := by
    intro j hj
    rcases mem_anchors.mp hj with ⟨hj0, u, hu⟩
    have hn := hN u
    have hg := hG u (by simpa [hu] using hj0)
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  omega

/-- The bounded-gap state cap is independent of row count and prefix length. -/
theorem bounded_gap_states {k l : ℕ} (a : Fin k → ℕ) (b : Fin l → ℕ)
    (M N G H : ℕ) (ha : ∀ u, a u ≤ M) (hb : ∀ v, b v ≤ N)
    (hG : ∀ u, a u ≠ 0 → M - a u ≤ G)
    (hH : ∀ v, b v ≠ 0 → N - b v ≤ H) :
    (mergeWords (anchorMask a M) (anchorMask b N)).card ≤
      delannoy (G + 1) (H + 1) := by
  rw [raw_count_last a b M N ha hb]
  exact delannoy_mono (anchor_gap_bound a M G ha hG) (anchor_gap_bound b N H hb hH)

/-- Row `i` is filled through column `i+1` and has gaps thereafter. -/
def staircase (r : ℕ) : Fin r → ℕ := fun i => i.val + 1

theorem staircase_bounded (G : ℕ) :
    (∀ u, staircase (G + 1) u ≤ G + 1) ∧
    (∀ u, G + 1 - staircase (G + 1) u ≤ G) := by
  constructor <;> intro u <;> have := u.isLt <;> simp only [staircase] <;> omega

theorem staircase_anchor_card (r : ℕ) : (anchors (staircase r)).card = r := by
  have h0 : 0 ∉ Finset.univ.image (staircase r) := by
    simp [staircase]
  have hi : Function.Injective (staircase r) := by
    intro i j hij
    apply Fin.ext
    simpa [staircase] using hij
  rw [anchors, Finset.erase_eq_of_notMem h0, Finset.card_image_of_injective _ hi]
  simp

/-- The gap cap is sharp on unary-letter profiles, for every pair of gap budgets. -/
theorem bounded_gap_sharp (G H : ℕ) :
    (mergeWords (anchorMask (staircase (G + 1)) (G + 1))
      (anchorMask (staircase (H + 1)) (H + 1))).card =
      delannoy (G + 1) (H + 1) := by
  rw [raw_count_last _ _ _ _ (staircase_bounded G).1 (staircase_bounded H).1]
  simp [stateCount, staircase_anchor_card]

theorem four_gap_cap_value : delannoy 5 5 = 1683 := by
  norm_num [delannoy]

end GapShapes
