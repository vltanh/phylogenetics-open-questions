module

public import TrinetDecomposition.Model

@[expose] public section

open Finset

namespace TrinetDecomposition

variable {L : Type} [DecidableEq L]

private theorem seed_subset_iterate (leaves : Finset L) (rule : PairRule L)
    (seed : Finset L) (k : ℕ) : seed ⊆ iterateRules leaves rule seed k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans subset_union_left

private theorem iterate_subset_closed {leaves seed cluster : Finset L} {rule : PairRule L}
    (h : Closed leaves rule cluster) (hs : seed ⊆ cluster) (k : ℕ) :
    iterateRules leaves rule seed k ⊆ cluster := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    intro z hz
    simp only [iterateRules, advance, mem_union, mem_filter] at hz
    rcases hz with hz | ⟨hz, x, hx, y, hy, hxy, hrule⟩
    · exact ih hz
    · exact h.2 x (ih hx) y (ih hy) hxy z hz hrule

private theorem iterate_fixed_or_growing (leaves : Finset L) (rule : PairRule L)
    (seed : Finset L) (k : ℕ) :
    advance leaves rule (iterateRules leaves rule seed k) = iterateRules leaves rule seed k ∨
      seed.card + k ≤ (iterateRules leaves rule seed k).card := by
  induction k with
  | zero => exact Or.inr (by simp [iterateRules])
  | succ k ih =>
    rcases ih with hfixed | hgrow
    · exact Or.inl (by simp only [iterateRules, hfixed])
    · by_cases hfixed : advance leaves rule (iterateRules leaves rule seed k) =
          iterateRules leaves rule seed k
      · exact Or.inl (by simp only [iterateRules, hfixed])
      · apply Or.inr
        have hss : iterateRules leaves rule seed k ⊂
            advance leaves rule (iterateRules leaves rule seed k) := by
          exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, Ne.symm hfixed⟩
        exact Nat.succ_le_of_lt (hgrow.trans_lt (card_lt_card hss))

theorem saturation_least_closed (leaves : Finset L) (rule : PairRule L) (seed : Finset L)
    (hseed : seed ⊆ leaves) (hnonempty : seed.Nonempty) :
    let result := iterateRules leaves rule seed leaves.card
    seed ⊆ result ∧ Closed leaves rule result ∧
      ∀ cluster, Closed leaves rule cluster → seed ⊆ cluster → result ⊆ cluster := by
  dsimp only
  let result := iterateRules leaves rule seed leaves.card
  have hAll : Closed leaves rule leaves := ⟨Subset.rfl, by intros; assumption⟩
  have hb : result ⊆ leaves := iterate_subset_closed hAll hseed _
  have hfixed : advance leaves rule result = result := by
    rcases iterate_fixed_or_growing leaves rule seed leaves.card with h | h
    · exact h
    · have hcard := card_le_card hb
      have hpos := card_pos.mpr hnonempty
      change seed.card + leaves.card ≤ result.card at h
      omega
  refine ⟨seed_subset_iterate _ _ _ _, ⟨hb, ?_⟩, ?_⟩
  · intro x hx y hy hxy z hz hRule
    change z ∈ result
    rw [← hfixed]
    exact mem_union_right _ (mem_filter.mpr ⟨hz, x, hx, y, hy, hxy, hRule⟩)
  · intro cluster hCluster hContained
    exact iterate_subset_closed hCluster hContained _

theorem pair_closures_enumerate (leaves : Finset L) (rule : PairRule L) (cluster : Finset L)
    (hcluster : Closed leaves rule cluster) (hcard : 2 ≤ cluster.card)
    (hlaminar : ∀ a b, Closed leaves rule a → Closed leaves rule b →
      (a ∩ b).Nonempty → a ⊆ b ∨ b ⊆ a) :
    ∃ x ∈ cluster, ∃ y ∈ cluster, x ≠ y ∧ pairClosure leaves rule x y = cluster := by
  classical
  obtain ⟨x, y, hx, hy, hne⟩ := one_lt_card_iff.mp hcard
  have hnonempty : (cluster.erase x).Nonempty := ⟨y, mem_erase.mpr ⟨hne.symm, hy⟩⟩
  obtain ⟨w, hw, hmax⟩ := exists_max_image (cluster.erase x)
    (fun z => (pairClosure leaves rule x z).card) hnonempty
  have least (z : L) (hz : z ∈ cluster.erase x) := saturation_least_closed leaves rule {x, z}
    (insert_subset (hcluster.1 hx) (singleton_subset_iff.mpr (hcluster.1 (mem_of_mem_erase hz)))) (by simp)
  have hW := least w hw
  refine ⟨x, hx, w, mem_of_mem_erase hw, (mem_erase.mp hw).1.symm, Subset.antisymm ?_ ?_⟩
  · exact hW.2.2 cluster hcluster (insert_subset hx (singleton_subset_iff.mpr (mem_of_mem_erase hw)))
  · intro z hz
    have hxW : x ∈ pairClosure leaves rule x w := hW.1 (by simp)
    by_cases hzx : z = x
    · simpa [hzx] using hxW
    have hZe := mem_erase.mpr ⟨hzx, hz⟩
    have hZ := least z hZe
    have hxZ : x ∈ pairClosure leaves rule x z := hZ.1 (by simp)
    have hzZ : z ∈ pairClosure leaves rule x z := hZ.1 (by simp)
    rcases hlaminar _ _ hZ.2.1 hW.2.1 ⟨x, mem_inter.mpr ⟨hxZ, hxW⟩⟩ with h | h
    · exact h hzZ
    · have heq := eq_of_subset_of_card_le h (hmax z hZe)
      unfold pairClosure at hzZ ⊢
      rwa [heq]

end TrinetDecomposition
