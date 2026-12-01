import HistoryGrowth.Embedding

namespace HistoryGrowth

theorem exists_balanced (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : Tree, leaves t = n ∧ Balanced t := by
  revert hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases h1 : n = 1
      · exact ⟨.leaf, h1.symm, trivial⟩
      have hn2 : 2 ≤ n := by omega
      have ha : 1 ≤ n / 2 := by omega
      have hb : 1 ≤ n - n / 2 := by omega
      obtain ⟨l, hl, hbl⟩ := ih (n / 2) (by omega) ha
      obtain ⟨r, hr, hbr⟩ := ih (n - n / 2) (by omega) hb
      refine ⟨.fork l r, ?_, ?_⟩
      · simp only [leaves, hl, hr]
        omega
      · exact ⟨hbl, hbr, by rw [hl, hr]; omega, by rw [hl, hr]; omega⟩

theorem balanced_hook_upper (t : Tree) (ht : Balanced t) :
    leaves t * hook t ≤ 4 ^ nodes t := by
  induction t with
  | leaf => simp [leaves, hook, nodes]
  | fork l r ihl ihr =>
      rcases ht with ⟨hbl, hbr, hlr, hrl⟩
      have hl := ihl hbl
      have hr := ihr hbr
      have hs := balanced_split_bound (leaves l) (leaves r)
        (leaves_pos l) (leaves_pos r) hlr hrl
      have he : leaves l + leaves r - 1 = nodes l + nodes r + 1 := by
        rw [leaves_eq_nodes_add_one l, leaves_eq_nodes_add_one r]
        omega
      rw [he] at hs
      calc
        leaves (.fork l r) * hook (.fork l r) =
            ((leaves l + leaves r) * (nodes l + nodes r + 1)) * (hook l * hook r) := by
          simp only [leaves, hook]
          ring
        _ ≤ (4 * leaves l * leaves r) * (hook l * hook r) :=
          Nat.mul_le_mul_right _ hs
        _ = 4 * ((leaves l * hook l) * (leaves r * hook r)) := by ring
        _ ≤ 4 * (4 ^ nodes l * 4 ^ nodes r) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul hl hr)
        _ = 4 ^ nodes (.fork l r) := by
          simp only [nodes, pow_add, pow_one]
          ring

theorem balanced_stem_lower (t : Tree) (ht : Balanced t) (k : ℕ) :
    leaves t * (k + 1) ^ nodes t ≤ 4 ^ nodes t * historyCount (stem t k) := by
  calc
    leaves t * (k + 1) ^ nodes t ≤ leaves t * (hook t * heapCount t (k + 1)) :=
      Nat.mul_le_mul_left _ (hook_heap_lower t (k + 1))
    _ = (leaves t * hook t) * heapCount t (k + 1) := by ring
    _ ≤ 4 ^ nodes t * heapCount t (k + 1) :=
      Nat.mul_le_mul_right _ (balanced_hook_upper t ht)
    _ ≤ 4 ^ nodes t * historyCount (stem t k) :=
      Nat.mul_le_mul_left _ (heap_le_history_stem t k)

/-- A finite, uniform lower bound at every pair of core and handle sizes. -/
theorem finite_construction (b k : ℕ) (hb : 1 ≤ b) :
    ∃ t : Tree, leaves t = b + k ∧
      b * (k + 1) ^ (b - 1) ≤ 4 ^ (b - 1) * historyCount t := by
  obtain ⟨c, hc, hbc⟩ := exists_balanced b hb
  have hn : nodes c = b - 1 := by
    have he := leaves_eq_nodes_add_one c
    omega
  exact ⟨stem c k, by rw [stem_leaves, hc], by
    simpa [hc, hn] using balanced_stem_lower c hbc k⟩

end HistoryGrowth
