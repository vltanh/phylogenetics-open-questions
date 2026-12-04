module

public import WidthExtrema.Binary
import all WidthExtrema.Defs

public noncomputable section
namespace WidthExtrema
open scoped BigOperators

private theorem leaf_binary : (Tree.node []).Binary := by
  intro d u hu
  cases d with
  | zero =>
      have he : u = Tree.node [] := by simpa [Tree.levelNodes] using hu
      simp [he, Tree.kids]
  | succ d => simp [levelNodes_node_succ] at hu

theorem caterpillar_binary (n : ℕ) : (caterpillar n).Binary := by
  induction n with
  | zero => exact leaf_binary
  | succ n ih =>
      intro d u hu
      cases d with
      | zero =>
          have he : u = caterpillar (n+1) := by simpa [Tree.levelNodes] using hu
          simp [he, caterpillar, Tree.kids]
      | succ d =>
          simp only [caterpillar, levelNodes_node_succ, List.mem_flatMap,
            List.mem_cons, List.not_mem_nil, or_false] at hu
          obtain ⟨v, hv, hu⟩ := hu
          rcases hv with rfl | rfl
          · exact leaf_binary d u hu
          · exact ih d u hu

theorem caterpillar_width (n d : ℕ) :
    (caterpillar n).width d = if d = 0 then 1 else if d ≤ n then 2 else 0 := by
  induction n generalizing d with
  | zero =>
      cases d with
      | zero => rfl
      | succ d => simp [caterpillar, width_node_succ]
  | succ n ih =>
      cases d with
      | zero => rfl
      | succ d =>
          cases d with
          | zero => simp [caterpillar, Tree.width, Tree.levelNodes, Tree.kids]
          | succ d =>
              simp only [caterpillar, width_node_succ, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, Nat.add_zero]
              rw [zero_add, ih]
              simp [Nat.add_le_add_iff_right]

theorem caterpillar_leaves (n : ℕ) : (caterpillar n).leaves = n+1 := by
  let t := caterpillar n
  let D := sizeOf t+1
  have hD : n ≤ D := by
    by_cases hz : n = 0
    · omega
    · by_contra! hb
      have hwidth := width_eq_zero_of_sizeOf_lt t n (by dsimp [D] at hb; omega)
      dsimp [t] at hwidth
      rw [caterpillar_width, if_neg hz, if_pos le_rfl] at hwidth
      contradiction
  have hf (d : ℕ) : t.forks d = if d < n then 1 else 0 := by
    dsimp [t]
    have hw := binary_width_succ _ (caterpillar_binary n) d
    rw [caterpillar_width, if_neg (Nat.succ_ne_zero d)] at hw
    by_cases h : d < n
    · rw [if_pos h, if_pos (by omega)] at *
      omega
    · rw [if_neg h, if_neg (by omega)] at *
      omega
  rw [binary_leaves_eq_forks _ (caterpillar_binary n)]
  change 1 + ∑ d ∈ Finset.range D, t.forks d = n+1
  simp_rw [hf]
  rw [← Finset.sum_filter]
  have he : (Finset.range D).filter (fun d => d < n) = Finset.range n := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [he, Nat.add_comm]

theorem caterpillar_gain (n : ℕ) (hn : 1 ≤ n) : (caterpillar n).gain = 1 := by
  let t := caterpillar n
  change t.gain = 1
  apply le_antisymm
  · apply Finset.sup_le
    intro d _
    dsimp [t]
    rw [caterpillar_width,caterpillar_width]
    split_ifs <;> omega
  · have h : t.width 1 - t.width 0 ≤ t.gain :=
      Finset.le_sup (f := fun d => t.width (d+1) - t.width d)
        (Finset.mem_range.mpr (by omega))
    simpa [t, caterpillar_width, hn] using h

theorem valid_gain_ge_one (t : Tree) (ht : t.Valid) (hn : 2 ≤ t.leaves) :
    1 ≤ t.gain := by
  have h : t.width 1 - t.width 0 ≤ t.gain :=
    Finset.le_sup (f := fun d => t.width (d+1) - t.width d)
      (Finset.mem_range.mpr (by omega))
  cases t with
  | node c =>
      cases c with
      | nil =>
          have h0 : (Tree.node []).leaves = 1 := by decide +kernel
          omega
      | cons u cs =>
          have hne := ht 0 (Tree.node (u::cs)) (by simp [Tree.levelNodes])
          simp only [Tree.kids, List.length_cons] at hne
          simp only [Tree.width, Tree.levelNodes, List.flatMap_cons, List.flatMap_nil,
            List.nil_append, List.append_nil, Tree.kids, List.length_cons, List.length_nil] at h
          omega

theorem minimum_one (n : ℕ) (hn : 2 ≤ n) :
    (∃ t : Tree, t.Valid ∧ t.leaves = n ∧ t.gain = 1) ∧
      ∀ t : Tree, t.Valid → t.leaves = n → 1 ≤ t.gain := by
  refine ⟨⟨caterpillar (n-1), ?_, (caterpillar_leaves _).trans (by omega),
    caterpillar_gain _ (by omega)⟩, ?_⟩
  · intro d u hu
    rcases caterpillar_binary (n-1) d u hu with h | h <;> omega
  · intro t ht h
    exact valid_gain_ge_one t ht (by omega)

end WidthExtrema
