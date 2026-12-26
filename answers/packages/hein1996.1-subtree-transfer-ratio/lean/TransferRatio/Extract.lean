module
public import TransferRatio.Neighbor
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem join_tree (h : t.leaves.Nodup) (g : u.leaves.Nodup) (d : Disjoint t.labels u.labels) :
    (Tree.fork t u).leaves.Nodup := by
  rw [Tree.leaves,List.nodup_append]
  refine ⟨h,g,?_⟩
  intro x i y j e
  subst y
  exact disjoint_left.mp d (List.mem_toFinset.mpr i) (List.mem_toFinset.mpr j)

theorem restricted_single (i : b ⊆ t.labels) (n : b.Nonempty) :
    b ∈ t.restriction b := restriction_mem.mpr ⟨n.ne_empty,_,at_root t,inter_eq_right.mpr i⟩

theorem restricting (t : Tree) (a : Block) :
    t.restriction (a ∩ t.labels) = t.restriction a := by
  ext v
  rw [restriction_mem,restriction_mem,and_congr_right_iff]
  intro _
  apply exists_congr
  intro w
  apply and_congr_right
  intro m
  rw [← inter_assoc,inter_eq_left.mpr (inter_subset_left.trans (below m))]

theorem restrict_fork (i : a ⊆ (Tree.fork t u).labels) (j : a.Nonempty) :
    (Tree.fork t u).restriction a = insert a (t.restriction a ∪ u.restriction a) := by
  ext v
  rw [mem_insert,mem_union]
  constructor
  · intro h
    obtain ⟨n,w,m,rfl⟩ := restriction_mem.mp h
    rw [Tree.clusters,mem_insert,mem_union] at m
    rcases m with rfl|m|m
    · rw [fork_labels] at i
      exact .inl (inter_eq_right.mpr i)
    · exact .inr (.inl (restriction_mem.mpr ⟨n,w,m,rfl⟩))
    exact .inr (.inr (restriction_mem.mpr ⟨n,w,m,rfl⟩))
  rintro (rfl|l|l)
  · exact restricted_single i j
  · obtain ⟨n,w,m,rfl⟩ := restriction_mem.mp l
    exact restriction_mem.mpr ⟨n,w,mem_insert_of_mem (mem_union.mpr (.inl m)),rfl⟩
  obtain ⟨n,w,m,rfl⟩ := restriction_mem.mp l
  exact restriction_mem.mpr ⟨n,w,mem_insert_of_mem (mem_union.mpr (.inr m)),rfl⟩

theorem restrict_disjoint (h : Disjoint a t.labels) : t.restriction a = ∅ := by
  ext v
  simp only [notMem_empty,iff_false]
  intro i
  obtain ⟨n,w,j,rfl⟩ := restriction_mem.mp i
  exact n (disjoint_iff_inter_eq_empty.mp (h.symm.mono_left (below j)))

theorem restrict_contains (h : t.labels ⊆ a) : t.restriction a = t.clusters := by
  rw [← restricting,inter_eq_right.mpr h,restrict_self]

theorem extract (h : t.leaves.Nodup) (n : a.Nonempty) (i : a ⊆ t.labels) :
    ∃ w : Tree, w.leaves.Nodup ∧ w.labels = a ∧ w.clusters = t.restriction a := by
  induction t generalizing a with
  | leaf x =>
    have s : a = (Tree.leaf x).labels := by
      obtain ⟨y,k⟩ := n
      rw [leaf_labels] at i ⊢
      exact Subset.antisymm i (singleton_subset_iff.mpr ((mem_singleton.mp (i k)) ▸ k))
    exact ⟨_,h,s.symm,by rw [s,restrict_self]⟩
  | fork l r f g =>
    obtain ⟨p,q,d⟩ := split_tree h
    rw [restrict_fork i n]
    rw [fork_labels] at i
    have eq : a ∩ l.labels ∪ a ∩ r.labels = a := by rw [← inter_union_distrib_left,inter_eq_left.mpr i]
    by_cases L : (a ∩ l.labels).Nonempty
    · obtain ⟨x,k,o,s⟩ := f p L inter_subset_right
      rw [restricting] at s
      by_cases R : (a ∩ r.labels).Nonempty
      · obtain ⟨y,j,w,t⟩ := g q R inter_subset_right
        rw [restricting] at t
        exact ⟨.fork x y,join_tree k j (by rw [o,w];exact d.mono inter_subset_right inter_subset_right),
          by rw [fork_labels,o,w,eq],by rw [Tree.clusters,o,w,eq,s,t]⟩
      have u := not_nonempty_iff_eq_empty.mp R
      rw [u,union_empty] at eq
      have a1 : a ⊆ l.labels := by rw [← eq];exact inter_subset_right
      exact ⟨_,k,o.trans eq,by rw [s,restrict_disjoint (disjoint_iff_inter_eq_empty.mpr u),
        union_empty,insert_eq_of_mem (restricted_single a1 n)]⟩
    have u := not_nonempty_iff_eq_empty.mp L
    rw [u,empty_union] at eq
    have a2 : a ⊆ r.labels := by rw [← eq];exact inter_subset_right
    obtain ⟨y,j,w,t⟩ := g q n a2
    exact ⟨_,j,w,by rw [t,restrict_disjoint (disjoint_iff_inter_eq_empty.mpr u),
      empty_union,insert_eq_of_mem (restricted_single a2 n)]⟩

end TransferRatio
