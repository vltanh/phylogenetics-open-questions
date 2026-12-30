module

public import ReachableNJ.Update

public section

namespace ReachableNJ

open Finset

variable {α ι : Type*} [DecidableEq α]

private lemma graft_member (t : ReachableNJ.Tree α) (x y z : α) (absent : y ∉ t.leaves) :
    z ∈ (Tree.graft x y t).leaves ↔ identify x y z ∈ t.leaves := by
  induction t with
  | leaf a =>
    have ne : y ≠ a := by simpa [Tree.leaves] using absent
    simp only [Tree.graft, identify]
    split_ifs <;> simp only [Tree.leaves, mem_union, mem_singleton] <;> grind
  | node l r il ir =>
    simp only [Tree.leaves, mem_union, not_or] at absent
    simp only [Tree.graft, Tree.leaves, mem_union, il absent.1, ir absent.2]

private lemma graft_well_formed (t : ReachableNJ.Tree α) (x y : α) (hne : x ≠ y)
    (ht : t.WellFormed) (absent : y ∉ t.leaves) : (Tree.graft x y t).WellFormed := by
  induction t with
  | leaf a => by_cases e : a = x <;> simp [Tree.graft,e,Tree.WellFormed,Tree.leaves,hne]
  | node l r il ir =>
    simp only [Tree.leaves, mem_union, not_or] at absent
    refine ⟨il ht.1 absent.1, ir ht.2.1 absent.2, disjoint_left.mpr ?_⟩
    intro z hl hr
    exact disjoint_left.mp ht.2.2 ((graft_member l x y z absent.1).mp hl)
      ((graft_member r x y z absent.2).mp hr)

private lemma graft_displays (t : ReachableNJ.Tree α) (x y : α) (q : Quartet α)
    (absent : y ∉ t.leaves) (hd : t.Displays (Quartet.map (identify x y) q)) :
    (Tree.graft x y t).Displays q := by
  have top (u : ReachableNJ.Tree α) (hy : y ∉ u.leaves)
      (h : Tree.Separates u.leaves (Quartet.map (identify x y) q)) :
      (Tree.graft x y u).Displays q := by
    apply displays_separation
    simpa only [Tree.Separates, graft_member u x y _ hy, Quartet.map, Function.comp_apply] using h
  induction t with
  | leaf a => exact top _ absent hd
  | node l r il ir =>
    rcases hd with h | h | h
    · exact top _ absent h
    · exact Or.inr (Or.inl (il (fun m => absent (mem_union_left _ m)) h))
    · exact Or.inr (Or.inr (ir (fun m => absent (mem_union_right _ m)) h))

private lemma graft_siblings (t : ReachableNJ.Tree α) (x y : α) (hx : x ∈ t.leaves) :
    Tree.Siblings x y (Tree.graft x y t) := by
  induction t with
  | leaf a =>
    have e : x = a := mem_singleton.mp hx
    simp [Tree.graft,e,Tree.Siblings]
  | node l r il ir =>
    exact Or.inr (Or.inr ((mem_union.mp hx).imp il ir))

/-- Expanding the chosen component in the specific reduced witness preserves
all original rows, including those dropped after the contraction. -/
theorem graft_witness (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S)
    (apart : ∀ i, Apart (Quartet.map (identify x y) (Q i)))
    (t : ReachableNJ.Tree α) (ht : t.WellFormed) (he : t.leaves = S.erase y)
    (hd : ∀ i, t.Displays (surviving Q x y i)) :
    (Tree.graft x y t).WellFormed ∧ (Tree.graft x y t).leaves = S ∧
      Tree.Siblings x y (Tree.graft x y t) ∧ ∀ i, (Tree.graft x y t).Displays (Q i) := by
  have absent : y ∉ t.leaves := by simp [he]
  refine ⟨graft_well_formed t x y hne ht absent, ?_, graft_siblings t x y
    (he.symm ▸ mem_erase.mpr ⟨hne,hx⟩), ?_⟩
  · ext z
    rw [graft_member t x y z absent, he, mem_erase]
    by_cases hz : z = y
    · simp [identify,hz,hne,hx,hy]
    · simp [identify,hz]
  · intro i
    exact graft_displays t x y (Q i) absent (display_restored Q S x y hx hne hm apart t he hd i)

private lemma siblings_twins (t : ReachableNJ.Tree α) (x y : α) (ht : t.WellFormed) (hne : x ≠ y)
    (h : Tree.Siblings x y t) : Twins t x y := by
  induction t with
  | leaf a => exact False.elim h
  | node l r il ir =>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h | h
    · refine ⟨by simp [Tree.leaves], by simp [Tree.leaves], hne, ?_⟩
      intro q hg hd
      exact Or.inl (separates_identify _ _ _ (by simp [Tree.leaves]) q
        (hd.resolve_right (not_or.mpr ⟨leaf_no_display _ q hg, leaf_no_display _ q hg⟩)))
    · refine ⟨by simp [Tree.leaves], by simp [Tree.leaves], hne, ?_⟩
      intro q hg hd
      exact Or.inl (separates_identify _ _ _ (by simp [Tree.leaves]) q
        (hd.resolve_right (not_or.mpr ⟨leaf_no_display _ q hg, leaf_no_display _ q hg⟩)))
    · exact twins_node l r ht.2.2 x y (Or.inl (il ht.1 h))
    · exact twins_node l r ht.2.2 x y (Or.inr (ir ht.2.1 h))

/-- A proposal passes exactly when some completion realizes the requested cherry. -/
theorem allowed_iff_siblings (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S) :
    Allowed Q S x y ↔ ∃ t : ReachableNJ.Tree α, t.WellFormed ∧ t.leaves = S ∧
      Tree.Siblings x y t ∧ ∀ i, t.Displays (Q i) := by
  constructor
  · rintro ⟨t,ht,he,hd⟩
    exact ⟨Tree.graft x y t, graft_witness Q S x y hx hy hne hm
      (fun i => display_apart _ _ (hd i)) t ht he (fun i => hd i.1)⟩
  · rintro ⟨t,ht,he,sib,hd⟩
    obtain ⟨u,hu,leaves,displays⟩ := pullback_full (S.erase y) id t ht
      ⟨x, mem_erase.mpr ⟨hne,hx⟩⟩ (fun _ hz => he.symm ▸ (mem_erase.mp hz).2)
    refine ⟨u,hu,leaves,fun i => displays _ (identified_mem Q S x y hx hne hm i) ?_⟩
    exact (siblings_twins t x y ht hne sib).2.2.2 _ (hg i) (hd i)

end ReachableNJ
