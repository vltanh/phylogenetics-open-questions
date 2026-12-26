module

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/

public import StairsTwo.Bounds
import all StairsTwo.Defs
import all StairsTwo.Branching
import all StairsTwo.Clades

public noncomputable section
namespace StairsTwo
open scoped BigOperators Nat

private inductive Frame where
  | hole
  | left (inside : Frame) (right : Tree)
  | right (left : Tree) (inside : Frame)
  deriving DecidableEq

private def Frame.fill : Frame → Tree → Tree
  | .hole, inner => inner
  | .left inside sibling, inner => .fork (inside.fill inner) sibling
  | .right sibling inside, inner => .fork sibling (inside.fill inner)

private theorem Frame.size_fill (c : Frame) (t : Tree) :
    (c.fill t).size + 1 = (c.fill .leaf).size + t.size := by
  induction c with
  | hole => simp [Frame.fill, Tree.size, Nat.add_comm]
  | left c r ih => simp only [Frame.fill, Tree.size]; omega
  | right l c ih => simp only [Frame.fill, Tree.size]; omega

private abbrev Cut := Tree × Frame

private def cutRoot (k : ℕ) (t : Tree) : Finset Cut :=
  if t.size = k then {(t,.hole)} else ∅

private def cutLeft (r : Tree) (x : Cut) : Cut := (x.1,.left x.2 r)

private def cutRight (l : Tree) (x : Cut) : Cut := (x.1,.right l x.2)

private def cuts (k : ℕ) : Tree → Finset Cut
  | .leaf => cutRoot k .leaf
  | .fork l r => cutRoot k (.fork l r) ∪
    (((cuts k l).image (cutLeft r)) ∪ ((cuts k r).image (cutRight l)))

private theorem cutRoot_mem {k : ℕ} {t : Tree} {x : Cut} :
    x ∈ cutRoot k t ↔ t.size = k ∧ x = (t,.hole) := by
  by_cases h : t.size=k <;> simp [cutRoot, h]

private theorem cuts_sound (k : ℕ) (t : Tree) (x : Cut) :
    x ∈ cuts k t ↔ x.1.size=k ∧ x.2.fill x.1=t := by
  induction t generalizing x with
  | leaf =>
    rw [cuts, cutRoot_mem]
    obtain ⟨inner,c⟩ := x
    constructor
    · rintro ⟨hk,hx⟩
      cases hx
      exact ⟨hk,rfl⟩
    · intro h
      cases c with
      | hole =>
        have hh := h.2
        change inner = Tree.leaf at hh
        subst inner
        exact ⟨h.1,rfl⟩
      | left c r => exact Tree.noConfusion h.2
      | right l c => exact Tree.noConfusion h.2
  | fork l r hl hr =>
    rw [cuts, Finset.mem_union, cutRoot_mem, Finset.mem_union]
    constructor
    · rintro (⟨hk,rfl⟩ | hh | hh)
      · exact ⟨hk,rfl⟩
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨hk,hy⟩ := (hl y).mp hy
        exact ⟨hk, by simp only [cutLeft, Frame.fill, hy]⟩
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨hk,hy⟩ := (hr y).mp hy
        exact ⟨hk, by simp only [cutRight, Frame.fill, hy]⟩
    · obtain ⟨inner,c⟩ := x
      rintro ⟨hk,hh⟩
      cases c with
      | hole =>
        change inner = l.fork r at hh
        subst inner
        exact Or.inl ⟨hk,rfl⟩
      | left c r' =>
        change Tree.fork (c.fill inner) r' = l.fork r at hh
        obtain ⟨hc,rfl⟩ := Tree.fork.inj hh
        exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨(inner,c), (hl _).mpr ⟨hk,hc⟩, rfl⟩))
      | right l' c =>
        change Tree.fork l' (c.fill inner) = l.fork r at hh
        obtain ⟨rfl,hc⟩ := Tree.fork.inj hh
        exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨(inner,c), (hr _).mpr ⟨hk,hc⟩, rfl⟩))

private theorem cuts_fork_card (k : ℕ) (l r : Tree) :
    (cuts k (l.fork r)).card =
      (if (l.fork r).size=k then 1 else 0) + (cuts k l).card + (cuts k r).card := by
  have root_disjoint : Disjoint (cutRoot k (l.fork r))
      (((cuts k l).image (cutLeft r)) ∪ ((cuts k r).image (cutRight l))) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨_, rfl⟩ := cutRoot_mem.mp hx
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨t,c⟩,_,he⟩ := Finset.mem_image.mp h
      exact Frame.noConfusion (congrArg Prod.snd he)
    · obtain ⟨⟨t,c⟩,_,he⟩ := Finset.mem_image.mp h
      exact Frame.noConfusion (congrArg Prod.snd he)
  have sub_disjoint : Disjoint ((cuts k l).image (cutLeft r)) ((cuts k r).image (cutRight l)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨⟨t,c⟩,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨u,d⟩,_,h⟩ := Finset.mem_image.mp hy
    exact Frame.noConfusion (congrArg Prod.snd h)
  have hleft : Function.Injective (cutLeft r) := by
    intro a b h
    have h1 := congrArg (@Prod.fst Tree Frame) h
    exact Prod.ext h1 (Frame.left.inj (congrArg Prod.snd h)).1
  have hright : Function.Injective (cutRight l) := by
    intro a b h
    have h1 := congrArg (@Prod.fst Tree Frame) h
    exact Prod.ext h1 (Frame.right.inj (congrArg Prod.snd h)).2
  rw [cuts, Finset.card_union_of_disjoint root_disjoint, Finset.card_union_of_disjoint sub_disjoint,
    Finset.card_image_of_injective _ hleft, Finset.card_image_of_injective _ hright]
  simp [cutRoot, apply_ite Finset.card, Nat.add_assoc]

private theorem marked_leaves (t : Tree) : (cuts 1 t).card = t.size := by
  induction t with
  | leaf => simp [cuts, cutRoot, Tree.size]
  | fork l r hl hr =>
    have h := l.size_pos
    have hr' := r.size_pos
    rw [cuts_fork_card, hl, hr]
    simp [Tree.size, show l.size+r.size ≠ 1 by omega]

private theorem internal_marks (k : ℕ) (hk : 2 ≤ k) (t : Tree) :
    ((cuts k t).card : ℝ) = accumulated (fun s => if s=k then 1 else 0) t := by
  induction t with
  | leaf => simp [cuts, cutRoot, Tree.size, accumulated, show 1≠k by omega]
  | fork l r hl hr =>
    rw [cuts_fork_card]
    simp only [Tree.size, Nat.cast_add, hl, hr, accumulated]
    by_cases h : l.size+r.size=k <;> simp [h] <;> ring

private def pooled (n k : ℕ) : Finset Cut := (allTrees n).biUnion (cuts k)

private theorem pooled_mem {n k : ℕ} {x : Cut} :
    x ∈ pooled n k ↔ x.1.size=k ∧ (x.2.fill x.1).size=n := by
  constructor
  · intro hx
    obtain ⟨t,ht,hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hk,rfl⟩ := (cuts_sound k t x).mp hx'
    exact ⟨hk,size_of_mem_allTrees ht⟩
  · rintro ⟨hk,hn⟩
    have h := (x.2.fill x.1).mem_allTrees
    rw [hn] at h
    exact Finset.mem_biUnion.mpr ⟨_,h,(cuts_sound k _ x).mpr ⟨hk,rfl⟩⟩

private theorem pooled_card (n k : ℕ) :
    (pooled n k).card = ∑ t ∈ allTrees n, (cuts k t).card := by
  apply Finset.card_biUnion
  intro a _ b _ h
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact h (((cuts_sound k a x).mp hx).2.symm.trans ((cuts_sound k b x).mp hy).2)

private theorem tree_size_one (t : Tree) (h : t.size=1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | fork l r =>
    have hl := l.size_pos
    have hr := r.size_pos
    simp only [Tree.size] at h
    omega

private theorem graft_count (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (pooled n k).card = (allTrees k).card * (pooled (n-k+1) 1).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun (x : Cut) _ => (x.1,(Tree.leaf,x.2)))
  · intro x hx
    obtain ⟨hsize,hroot⟩ := pooled_mem.mp hx
    have hmem := x.1.mem_allTrees
    rw [hsize] at hmem
    apply Finset.mem_product.mpr
    refine ⟨hmem, pooled_mem.mpr ⟨rfl,?_⟩⟩
    have hu := x.2.size_fill x.1
    dsimp
    omega
  · intro a _ b _ h
    have h1 : a.1=b.1 := congrArg (fun x : Tree × Cut => x.1) h
    exact Prod.ext h1 (congrArg (fun x : Tree × Cut => x.2.2) h)
  · rintro ⟨inner, base, c⟩ h
    obtain ⟨ht,hx⟩ := Finset.mem_product.mp h
    obtain ⟨hs,hc⟩ := pooled_mem.mp hx
    have hs' : base.size=1 := hs
    have hbase := tree_size_one base hs'
    subst base
    have hi : inner.size=k := size_of_mem_allTrees ht
    have hfill := c.size_fill inner
    refine ⟨(inner,c), pooled_mem.mpr ⟨hi,?_⟩, rfl⟩
    change (c.fill .leaf).size = n-k+1 at hc
    change (c.fill inner).size=n
    omega

private theorem uniform_weight (t : Tree) : t.weight .uniform = 1 := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.weight, branchWeight, hl, hr]

private theorem uniform_card (n : ℕ) (hn : 1 ≤ n) : (allTrees n).card = catalan (n-1) := by
  have ht := uniform_total (n-1)
  have he : n-1+1 = n := by omega
  simpa [total, he, uniform_weight] using ht

theorem pda_expected_graft (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    expectedClades .uniform n k =
      ((n-k+1 : ℕ) : ℝ) * catalan (k-1) * catalan (n-k) / catalan (n-1) := by
  have hnum : (∑ t ∈ allTrees n, accumulated (fun s => if s=k then 1 else 0) t) =
      ((pooled n k).card : ℝ) := by rw [pooled_card]; push_cast; simp [internal_marks k hk]
  have hleaf (m : ℕ) : (pooled m 1).card = (allTrees m).card*m := by
    rw [pooled_card]
    simp_rw [marked_leaves]
    rw [Finset.sum_congr rfl (fun t ht => size_of_mem_allTrees ht)]
    simp
  rw [expectedClades, average]
  simp only [uniform_weight, Nat.cast_one, one_mul]
  rw [hnum, graft_count n k (by omega) hkn, hleaf,
    uniform_card k (by omega), uniform_card (n-k+1) (by omega),
    show total .uniform n = catalan (n-1) by
      simpa [show n-1+1=n by omega] using uniform_total (n-1)]
  simp only [Nat.add_sub_cancel, Nat.cast_mul]
  ring

end StairsTwo
