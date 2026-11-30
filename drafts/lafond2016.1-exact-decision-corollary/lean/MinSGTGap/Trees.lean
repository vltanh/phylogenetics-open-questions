import MinSGTGap.Defs

namespace MinSGTGap
variable {A : Type*} [DecidableEq A]

theorem leaves_nonempty (t : Tree A) : (leaves t).Nonempty := by
  induction t with
  | leaf a => exact ⟨a,by simp [leaves]⟩
  | fork l r ih _ =>
    rcases ih with ⟨a,ha⟩
    exact ⟨a,Finset.mem_union.mpr (Or.inl ha)⟩

theorem subtree_refl (t : Tree A) : Subtree t t := by
  cases t <;> simp [Subtree]

theorem subtree_leaves {u t : Tree A} (h : Subtree u t) : leaves u ⊆ leaves t := by
  induction t with
  | leaf a =>
    have hu : u = .leaf a := h
    subst u
    exact Finset.Subset.refl _
  | fork l r ihl ihr =>
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ihl h) Finset.subset_union_left
    · exact Finset.Subset.trans (ihr h) Finset.subset_union_right

theorem subtree_trans {u v t : Tree A} (hu : Subtree u v) (hv : Subtree v t) :
    Subtree u t := by
  induction t generalizing v with
  | leaf a =>
    have heq : v = .leaf a := hv
    simpa [heq] using hu
  | fork l r ihl ihr =>
    rcases hv with rfl | hv | hv
    · exact hu
    · exact Or.inr (Or.inl (ihl hu hv))
    · exact Or.inr (Or.inr (ihr hu hv))

theorem valid_subtree {u t : Tree A} (ht : Valid t) (hu : Subtree u t) : Valid u := by
  induction t with
  | leaf a =>
    have heq : u = .leaf a := hu
    subst u
    exact ht
  | fork l r ihl ihr =>
    rcases hu with rfl | hu | hu
    · exact ht
    · exact ihl ht.1 hu
    · exact ihr ht.2.1 hu

/-- Tree clades sharing a leaf are nested; this is proved from the concrete
binary tree and its pairwise-disjoint child leaf sets. -/
theorem subtree_laminar {t u v : Tree A} (ht : Valid t)
    (hu : Subtree u t) (hv : Subtree v t) {a : A}
    (hau : a ∈ leaves u) (hav : a ∈ leaves v) :
    Subtree u v ∨ Subtree v u := by
  induction t generalizing u v with
  | leaf x =>
    have eu : u = .leaf x := hu
    have ev : v = .leaf x := hv
    subst u
    subst v
    exact Or.inl (subtree_refl _)
  | fork l r ihl ihr =>
    rcases hu with rfl | hul | hur
    · exact Or.inr hv
    · rcases hv with rfl | hvl | hvr
      · exact Or.inl (Or.inr (Or.inl hul))
      · exact ihl ht.1 hul hvl hau hav
      · exact False.elim ((Finset.disjoint_left.mp ht.2.2)
          (subtree_leaves hul hau) (subtree_leaves hvr hav))
    · rcases hv with rfl | hvl | hvr
      · exact Or.inl (Or.inr (Or.inr hur))
      · exact False.elim ((Finset.disjoint_left.mp ht.2.2)
          (subtree_leaves hvl hav) (subtree_leaves hur hau))
      · exact ihr ht.2.1 hur hvr hau hav

theorem no_crossing_triple {l r : Tree A} (hv : Valid (.fork l r))
    {a b c : A} (ha : a ∈ leaves l) (hb : b ∈ leaves r)
    (hc : c ∈ leaves (.fork l r)) : ¬ Displays (.fork l r) a b c := by
  rintro ⟨u,hu,hua,hub,huc⟩
  rcases hu with rfl | hu | hu
  · exact huc hc
  · exact (Finset.disjoint_left.mp hv.2.2) (subtree_leaves hu hub) hb
  · exact (Finset.disjoint_left.mp hv.2.2) ha (subtree_leaves hu hua)

theorem displays_swap {t : Tree A} {a b c : A} : Displays t a b c ↔ Displays t b a c := by
  constructor <;> rintro ⟨u,hu,ha,hb,hc⟩ <;> exact ⟨u,hu,hb,ha,hc⟩

theorem leaf_count (t : Tree A) (ht : Valid t) :
    internalCount t + 1 = (leaves t).card := by
  induction t with
  | leaf a => simp [internalCount,leaves]
  | fork l r ihl ihr =>
    rw [leaves, Finset.card_union_of_disjoint ht.2.2]
    have hl := ihl ht.1
    have hr := ihr ht.2.1
    simp only [internalCount]
    omega

end MinSGTGap
