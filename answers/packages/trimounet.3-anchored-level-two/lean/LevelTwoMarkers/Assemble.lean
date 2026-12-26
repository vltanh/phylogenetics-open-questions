module

public import LevelTwoMarkers.Rank

@[expose] public section

namespace LevelTwoMarkers

variable {L : Type}

lemma sorted_rank [DecidableEq L] (xs ys : List L) (d : ℕ) (hn : ys.Nodup) (hp : xs.Perm ys)
    (hb : xs.length ≤ 2 ^ d) (cmp : L → L → Bool)
    (hcmp : ∀ x y, x ∈ ys → y ∈ ys → x ≠ y →
      (cmp x y = true ↔ projectSide (comparisonPair x y) ys = [x,y])) :
    (tracedSort cmp d xs).1 = ys := by
  let rank (x y : L) := decide (ys.idxOf x ≤ ys.idxOf y)
  have agree : tracedSort cmp d xs = tracedSort rank d xs := by
    symm
    refine replay_sort cmp rank d xs ?_
    intro p h
    obtain ⟨hx,hy,hne⟩ := merge_pairs cmp d xs (hp.symm.nodup hn) p h
    have ha := hp.subset hx
    have hb := hp.subset hy
    exact Bool.eq_iff_iff.mpr (by
      rw [hcmp _ _ ha hb hne,pair_rank _ _ _ hn ha hb hne]; simp [rank])
  rw [agree]
  have hv := (sort_perm rank d xs).trans hp
  have ht : ∀ x y z, rank x y = true → rank y z = true → rank x z = true := by
    simp only [rank,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hc : ∀ x y, (rank x y || rank y x) = true := by
    simp only [rank,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  refine List.Perm.eq_of_pairwise ?_ (traced_order rank d xs hb ht hc) ?_ hv
  · intro a b ha _ hab hba
    simp only [rank,decide_eq_true_eq] at hab hba
    exact (List.idxOf_inj (hv.subset ha)).mp (le_antisymm hab hba)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h
    simp only [rank,hn.idxOf_getElem,decide_eq_true_eq]
    exact h.le

theorem arc_identification (kind : Shape) : Function.Injective (sideView kind) := by
  unfold Function.Injective
  cases kind <;> decide

lemma bucket_partition (kind : Shape) (locate : L → ℕ × Bool) (xs : List L)
    (h : ∀ x ∈ xs, ∃ i, locate x = sideView kind i) :
    ∑ i, (bucket kind xs locate i).length = xs.length := by
  induction xs with
  | nil => simp [bucket]
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have he (i : Side) : (bucket kind (x :: xs) locate i).length =
        (bucket kind xs locate i).length + if a = i then 1 else 0 := by
      simp [bucket,List.filter_cons,ha,(arc_identification kind).eq_iff]
      split <;> simp
    simp_rw [he]
    rw [Finset.sum_add_distrib,ht]
    simp

lemma bucket_perm (kind : Shape) (xs : List L) (R : Words L) (locate : L → ℕ × Bool)
    (hm : DistinctSides xs R)
    (hl : ∀ i x, x ∈ R i → locate x = sideView kind i) (i : Side) :
    (bucket kind xs locate i).Perm (R i) := by
  apply (List.perm_ext_iff_of_nodup (hm.1.filter _) (hm.2.1 i)).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨j,hj,_⟩ := hm.2.2.2 x hx
    have hj' := arc_identification kind ((hl j _ hj).symm.trans he)
    exact hj' ▸ hj
  · exact fun he => ⟨hm.2.2.1 i x he,hl i _ he⟩

/-- Conditional on decoded trinet views, sorting reconstructs every oriented side.
The sum counts comparisons in the actual merge traces. -/
theorem trinet_assembly {L : Type} [DecidableEq L] (kind : Shape) (xs : List L)
    (R : Words L) (locate : L → ℕ × Bool) (cmp : Side → L → L → Bool)
    (hm : DistinctSides xs R) (h : Reads kind R locate cmp) :
    (∀ i, (assemble kind xs locate cmp i).1 = R i) ∧
    ∑ i, (assemble kind xs locate cmp i).2.length ≤ xs.length * (xs.length.log2 + 1) := by
  constructor
  · intro i
    exact sorted_rank _ _ _ (hm.2.1 i) (bucket_perm kind xs R locate hm h.1 i)
      ((List.length_filter_le _ xs).trans Nat.lt_log2_self.le) (cmp i) (h.2 i)
  · have he := bucket_partition kind locate xs (by
      intro x hx
      obtain ⟨i,hi,_⟩ := hm.2.2.2 x hx
      exact ⟨i,h.1 _ _ hi⟩)
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => sort_cost (cmp i) (xs.length.log2 + 1) (bucket kind xs locate i))).trans ?_
    rw [← Finset.sum_mul,he]

end LevelTwoMarkers
