import Mathlib

/-!
The common-prefix block arithmetic giving a uniform upper bound for every
endpoint permutation, rather than just the reversed endpoint family.
Concrete prefix blocks are identified in the manuscript. No ratio bound
is an input assumption: it follows from pair counts and clade separation.
-/

noncomputable section

namespace GeodesicNNIGap


/-- A common prefix boundary for an actual permutation of merger positions. -/
def CommonCut {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) : Prop :=
  ∀ i, (i.val < k ↔ (σ i).val < k)

/-- An inversion of an actual permutation cannot cross a common prefix cut. -/
theorem common_cut_no_inversion {m : ℕ} (σ : Equiv.Perm (Fin m))
    (k : ℕ) (hc : CommonCut σ k) (i j : Fin m)
    (hi : i.val < k) (hj : k ≤ j.val) : σ i < σ j := by
  have hi' : (σ i).val < k := (hc i).mp hi
  have hj' : ¬ (σ j).val < k := fun h => (not_lt_of_ge hj) ((hc j).mpr h)
  change (σ i).val < (σ j).val
  omega

def blockDefect (bs : List ℕ) : ℕ := (bs.map (fun b => b-1)).sum

def blockPairs (bs : List ℕ) : ℕ := (bs.map (fun b => b.choose 2)).sum

theorem choose_increment_merge (r s : ℕ) :
    (r+1).choose 2 + (s+1).choose 2 ≤ (r+s+1).choose 2 := by
  have he (k : ℕ) : ((k+1).choose 2 : ℝ) = (k:ℝ)*((k:ℝ)+1)/2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have hp : (0:ℝ) ≤ (r:ℝ)*(s:ℝ) := mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)
  have h : ((r+1).choose 2 : ℝ) + ((s+1).choose 2 : ℝ) ≤
      ((r+s+1).choose 2 : ℝ) := by
    rw [he r, he s, he (r+s)]
    push_cast
    nlinarith
  exact_mod_cast h

/-- Combining positive blocks never increases the maximal pair count for a
fixed sum of block-size-minus-one defects. -/
theorem block_pairs_bound (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b) :
    blockPairs bs ≤ (blockDefect bs+1).choose 2 := by
  induction bs with
  | nil => norm_num [blockPairs, blockDefect]
  | cons b bs ih =>
      have hb : 1 ≤ b := hpos b (by simp)
      have hs : ∀ c ∈ bs, 0 < c := fun c hc => hpos c (by simp [hc])
      have hi := ih hs
      have hm := choose_increment_merge (b-1) (blockDefect bs)
      rw [Nat.sub_add_cancel hb] at hm
      simp only [blockPairs, blockDefect, List.map_cons, List.sum_cons] at hi hm ⊢
      omega

/-- The defect equals the number of non-boundary positions. -/
theorem block_defect_add_length (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b) :
    blockDefect bs + bs.length = bs.sum := by
  induction bs with
  | nil => simp [blockDefect]
  | cons b bs ih =>
      have hb : 1 ≤ b := hpos b (by simp)
      have hi := ih (fun c hc => hpos c (by simp [hc]))
      simp only [blockDefect, List.map_cons, List.sum_cons, List.length_cons] at hi ⊢
      omega

theorem block_defect_bound (bs : List ℕ) (hne : bs ≠ [])
    (hpos : ∀ b ∈ bs, 0 < b) : blockDefect bs+1 ≤ bs.sum := by
  have h := block_defect_add_length bs hpos
  have hl : 0 < bs.length := List.length_pos_iff.mpr hne
  omega

theorem zero_block_defect_no_pairs (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b)
    (hz : blockDefect bs = 0) : blockPairs bs = 0 := by
  have h := block_pairs_bound bs hpos
  rw [hz] at h
  norm_num at h
  exact h

/-- Uniform ordinary-NNI ratio bound from actual inversion-block counts and
the clade-difference lower bound. The distinct-topology assumption is explicit. -/
theorem itinerary_ratio_from_blocks (bs : List ℕ) (K D : ℕ) (hne : bs ≠ [])
    (hpos : ∀ b ∈ bs, 0 < b) (hr : 0 < blockDefect bs)
    (hK : K ≤ blockPairs bs) (hD : blockDefect bs ≤ D) :
    (K:ℝ)/(D:ℝ) ≤ ((blockDefect bs:ℝ)+1)/2 ∧
      (K:ℝ)/(D:ℝ) ≤ (bs.sum:ℝ)/2 := by
  have hp : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le hr hD
  have hd : (blockDefect bs:ℝ) ≤ D := by exact_mod_cast hD
  have hk : (K:ℝ) ≤ ((blockDefect bs+1).choose 2:ℝ) := by
    exact_mod_cast hK.trans (block_pairs_bound bs hpos)
  rw [Nat.cast_choose_two] at hk
  push_cast at hk
  have hnonneg : (0:ℝ) ≤ (blockDefect bs:ℝ)+1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hd hnonneg
  have hfirst : (K:ℝ)/(D:ℝ) ≤ ((blockDefect bs:ℝ)+1)/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hb : (blockDefect bs:ℝ)+1 ≤ (bs.sum:ℝ) := by
    exact_mod_cast block_defect_bound bs hne hpos
  linarith

end GeodesicNNIGap
