module

public import Bicomb.GrowthTree

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {a b c x : Labels} {t u h : Hierarchy}

private theorem complementary_left (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    (hc : c ∈ t) (hv : (a ∪ b) \ c ∈ fork a b t u) : c = a := by
  have hs := Growth.below ht hc
  rcases Finset.mem_insert.mp hv with he | hv
  · obtain ⟨_, _, hb⟩ := Growth.subtree ht hc
    obtain ⟨i, hi⟩ := Shape.tips hb
    have hi' : i ∈ (a ∪ b) \ c := by rw [he]; exact Finset.mem_union_left b (hs hi)
    exact ((Finset.mem_sdiff.mp hi').2 hi).elim
  rcases Finset.mem_union.mp hv with hl | hr
  · obtain ⟨i, hi⟩ := Shape.tips hu
    have hia := fun (h : i ∈ a) => Finset.disjoint_left.mp hd h hi
    exact (hia (Growth.below ht hl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ hi, fun hic => hia (hs hic)⟩))).elim
  refine Finset.Subset.antisymm hs ?_
  intro i hi
  by_contra hni
  exact Finset.disjoint_left.mp hd hi (Growth.below hu hr (Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left _ hi, hni⟩))

/-- The root children are precisely the clusters with a complementary cluster. -/
theorem complementary_fork (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    (fork a b t u).filter (fun c => (a ∪ b) \ c ∈ fork a b t u) = {a, b} := by
  have ha : a ∈ fork a b t u :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (binary_root ht))
  have hb : b ∈ fork a b t u :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root hu))
  ext c
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hv⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rw [Finset.sdiff_self] at hv
      obtain ⟨_, _, hempty⟩ := Growth.subtree (Binary.node ht hu hd) hv
      exact (Finset.not_nonempty_empty (Shape.tips hempty)).elim
    rcases Finset.mem_union.mp hc with hc | hc
    · exact .inl (complementary_left ht hu hd hc hv)
    · rw [Finset.union_comm, Shape.fork_comm] at hv
      exact .inr (complementary_left hu ht hd.symm hc hv)
  · rintro (rfl | rfl)
    · rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
      exact ⟨ha, hb⟩
    · rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
      exact ⟨hb, ha⟩

theorem rootProduct_fork (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    rootProduct (a ∪ b) (fork a b t u) = (a.card : ℝ) * b.card := by
  have hne : a ≠ b := by
    intro e
    obtain ⟨i, hi⟩ := Shape.tips ht
    exact Finset.disjoint_left.mp hd hi (e ▸ hi)
  unfold rootProduct
  rw [← Finset.sum_filter, complementary_fork ht hu hd, Finset.sum_pair hne,
    Finset.union_sdiff_left, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd,
    Finset.sdiff_eq_self_of_disjoint hd.symm]
  ring

theorem rootProduct_leaf (i : ℕ) : rootProduct {i} {{i}} = 0 := by
  simp [rootProduct]

theorem rootProduct_pos (hb : Binary x h) (hx : 2 ≤ x.card) : 0 < rootProduct x h := by
  cases hb with
  | leaf => simp at hx
  | node ht hu hd =>
    rw [rootProduct_fork ht hu hd]
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (Shape.tips ht)))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr (Shape.tips hu)))

theorem rootProduct_image (x : Labels) (h : Hierarchy) (σ : Equiv.Perm ℕ) :
    rootProduct (x.image σ) (h.image (Finset.image σ)) = rootProduct x h := by
  have hinj := Finset.image_injective σ.injective
  unfold rootProduct
  rw [Finset.sum_image hinj.injOn]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hm : (x \ c).image σ ∈ h.image (Finset.image σ) ↔ x \ c ∈ h := by
    constructor
    · intro hmem
      obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hmem
      exact hinj he ▸ hd
    · exact Finset.mem_image_of_mem _
  simp only [← Finset.image_sdiff x c σ.injective, hm, Finset.card_image_of_injective _ σ.injective]

end Bicomb
