module

public import IExtrema.Bounds
import all IExtrema.Defs
import all IExtrema.Bounds

public noncomputable section
namespace IExtrema

theorem graft_mem_shapesAt {h n : ℕ} {cs : List Summary}
    (hsize : (cs.map Summary.leaves).sum = n) (hd : 2 ≤ cs.length) (hln : cs.length ≤ n)
    (hc : ∀ t ∈ cs, 1 ≤ t.leaves ∧ t.leaves < n ∧ t ∈ shapesAt h t.leaves) :
    graft cs ∈ shapesAt (h + 1) n := by
  classical
  have hn : n ≠ 1 := by omega
  simp only [shapesAt, dite_eq_right hn]
  refine Finset.mem_biUnion.mpr ⟨cs.length, Finset.mem_Icc.mpr ⟨hd, hln⟩, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨cs.get, ?_, by rw [List.ofFn_get]⟩, hsize⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have ht := hc _ (List.get_mem cs i)
  exact Finset.mem_biUnion.mpr ⟨(cs.get i).leaves, Finset.mem_Ico.mpr ⟨ht.1, ht.2.1⟩, ht.2.2⟩

def star (n : ℕ) : Summary := if n = 1 then leaf else graft (List.replicate n leaf)

theorem star_leaves (n : ℕ) : (star n).leaves = n := by
  unfold star
  split
  · subst n
    rfl
  · simp [graft, leaf]

theorem star_scores (n : ℕ) :
    (star n).eligible = 0 ∧ (star n).score = 0 ∧ (star n).corrected = 0 := by
  unfold star
  split
  · simp [leaf]
  · have hn : ¬(n = 2 ∧ 4 ≤ n) := by omega
    simp [graft, leaf, hn]

theorem star_mem_at {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) : star n ∈ shapesAt h n := by
  rcases h with _ | h
  · omega
  by_cases hn₁ : n = 1
  · subst n
    simpa [star] using leaf_mem_shapesAt (h + 1)
  · simp only [star, ite_eq_right hn₁]
    refine graft_mem_shapesAt (by simp [leaf]) (by simp; omega) (by simp) ?_
    intro t ht
    have htleaf := (List.mem_replicate.mp ht).2
    subst t
    exact ⟨by decide, by change 1 < n; omega, leaf_mem_shapesAt h⟩

theorem star_mem {n : ℕ} (hn : 1 ≤ n) : star n ∈ shapes n := star_mem_at hn hn

theorem graft_pair_mem {h : ℕ} {a b : Summary}
    (ha : a ∈ shapesAt h a.leaves) (hb : b ∈ shapesAt h b.leaves) :
    graft [a, b] ∈ shapesAt (h + 1) (a.leaves + b.leaves) := by
  have hap := (shapesAt_leaf_count ha).2
  have hbp := (shapesAt_leaf_count hb).2
  refine graft_mem_shapesAt (by simp) (by simp) (by simp; omega) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨hap, by omega, ha⟩
  · exact ⟨hbp, by omega, hb⟩

theorem mean_zero_witness {n : ℕ} (hn : 4 ≤ n) :
    ∃ t ∈ meanDomain n, t.score = 0 ∧ t.corrected = 0 := by
  classical
  let i := n / 2
  let j := (n + 1) / 2
  have hsum : i + j = n := by dsimp [i, j]; omega
  have hij : i ≤ j := by dsimp [i, j]; omega
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hj : 1 ≤ j := hi.trans hij
  have hpre : 1 ≤ n - 1 := by omega
  have ha : star i ∈ shapesAt (n - 1) (star i).leaves := by
    simpa only [star_leaves] using star_mem_at hpre hi
  have hb : star j ∈ shapesAt (n - 1) (star j).leaves := by
    simpa only [star_leaves] using star_mem_at hpre hj
  have ht := graft_pair_mem ha hb
  rw [star_leaves, star_leaves, hsum, show n - 1 + 1 = n by omega] at ht
  refine ⟨graft [star i, star j], Finset.mem_filter.mpr ⟨ht, Or.inr ?_⟩, ?_⟩
  · simp [graft, star_leaves, hsum, hn, (star_scores i).1, (star_scores j).1]
  · rcases star_scores i with ⟨_, his, hic⟩
    rcases star_scores j with ⟨_, hjs, hjc⟩
    have hz : j - (n + 1) / 2 = 0 := Nat.sub_self _
    simp [graft, star_leaves, hsum, hn, max_eq_right hij, hz, his, hic, hjs, hjc]

theorem mean_one_witness {n : ℕ} (hn : 4 ≤ n) :
    ∃ t ∈ meanDomain n, t.score = (t.eligible : ℚ) := by
  classical
  have ha := leaf_mem_shapesAt (n - 1)
  have hb : star (n - 1) ∈ shapesAt (n - 1) (star (n - 1)).leaves := by
    simpa only [star_leaves] using star_mem_at (n := n - 1) (h := n - 1) (by omega) (by omega)
  have ht := graft_pair_mem (a := leaf) ha hb
  rw [star_leaves, show leaf.leaves + (n - 1) = n by change 1 + (n - 1) = n; omega,
    show n - 1 + 1 = n by omega] at ht
  refine ⟨graft [leaf, star (n - 1)], Finset.mem_filter.mpr ⟨ht, Or.inr ?_⟩, ?_⟩
  · simp [graft, star_leaves, leaf, show 1 + (n - 1) = n by omega, hn, (star_scores _).1]
  · have hpos : 0 < n - 1 - (n + 1) / 2 := by omega
    simp [graft, star_leaves, leaf, show 1 + (n - 1) = n by omega, hn,
      max_eq_right (show 1 ≤ n - 1 by omega), (star_scores _).1, (star_scores _).2.1,
      Nat.ne_of_gt hpos]


private def oneFive : Summary := graft [leaf, star 4]

private theorem oneFive_stats :
    oneFive.leaves = 5 ∧ oneFive.eligible = 1 ∧ oneFive.corrected = 1 := by
  norm_num [oneFive, graft, star_leaves, leaf, (star_scores 4).1, (star_scores 4).2.2]

private theorem oneFive_mem_at {h : ℕ} (hh : 2 ≤ h) : oneFive ∈ shapesAt h 5 := by
  cases h with
  | zero => omega
  | succ h =>
    have hs : star 4 ∈ shapesAt h (star 4).leaves := by
      simpa only [star_leaves] using star_mem_at (h := h) (n := 4) (by omega) (by decide)
    simpa [oneFive, star_leaves, leaf] using graft_pair_mem (a := leaf) (leaf_mem_shapesAt h) hs

theorem corrected_mean_one_witness {n : ℕ} (hn : n = 5 ∨ 7 ≤ n) :
    ∃ t ∈ meanDomain n, t.corrected = (t.eligible : ℚ) := by
  classical
  rcases hn with rfl | hn
  · refine ⟨oneFive, Finset.mem_filter.mpr ⟨oneFive_mem_at (by decide), Or.inr ?_⟩, ?_⟩
    · rw [oneFive_stats.2.1]
      decide
    · rw [oneFive_stats.2.1, oneFive_stats.2.2]
      norm_num
  · let cs := oneFive :: List.replicate (n - 5) leaf
    have hsize : (cs.map Summary.leaves).sum = n := by
      simp [cs, oneFive_stats.1, leaf]
      omega
    have hd : 3 ≤ cs.length := by simp [cs]; omega
    have hdn : cs.length ≤ n := by simp [cs]; omega
    have ht : graft cs ∈ shapesAt (n - 1 + 1) n := by
      refine graft_mem_shapesAt hsize (by omega) hdn ?_
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hleaf
      · have hm : oneFive ∈ shapesAt (n - 1) oneFive.leaves := by
          simpa [oneFive_stats.1] using oneFive_mem_at (h := n - 1) (by omega)
        exact ⟨by rw [oneFive_stats.1]; decide, by rw [oneFive_stats.1]; omega, hm⟩
      · have he := (List.mem_replicate.mp hleaf).2
        subst t
        exact ⟨by decide, by change 1 < n; omega, leaf_mem_shapesAt _⟩
    rw [show n - 1 + 1 = n by omega] at ht
    have hroot : ¬ cs.length = 2 := by omega
    have hg : (graft cs).eligible = 1 ∧ (graft cs).corrected = 1 := by
      simp only [graft, hroot, false_and, ite_false, ite_true, zero_add]
      simp [cs, leaf, oneFive_stats]
    refine ⟨graft cs, Finset.mem_filter.mpr ⟨ht, Or.inr (by rw [hg.1]; decide)⟩, ?_⟩
    rw [hg.1, hg.2]
    norm_num


end IExtrema
