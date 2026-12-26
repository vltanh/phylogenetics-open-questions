module
public import TransferRatio.Extract
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem side_fork (a : t.labels.Nonempty) (d : Disjoint t.labels u.labels) :
    (Tree.fork t u).restriction t.labels = t.clusters := by
  rw [restrict_fork (by rw [fork_labels];exact subset_union_left) a,
    restrict_disjoint d,union_empty,restrict_self,insert_eq_of_mem (at_root _)]

theorem side_other (a : u.labels.Nonempty) (d : Disjoint t.labels u.labels) :
    (Tree.fork t u).restriction u.labels = u.clusters := by
  rw [restrict_fork (by rw [fork_labels];exact subset_union_right) a,
    restrict_disjoint d.symm,empty_union,restrict_self,insert_eq_of_mem (at_root _)]

theorem fork_comm (t u : Tree) : (Tree.fork t u).clusters = (Tree.fork u t).clusters := by
  rw [Tree.clusters,Tree.clusters,union_comm t.labels,union_comm t.clusters]

theorem swap_rest (t u : Tree) (a : Block) :
    (Tree.fork t u).restriction a = (Tree.fork u t).restriction a := by
  unfold Tree.restriction
  rw [fork_comm]

structure Plug (t u : Tree) (v : Block) (s : Tree) : Prop where
  nodup : s.leaves.Nodup
  labels : s.labels = t.labels ∪ u.labels
  keep : s.restriction t.labels = t.clusters
  extra : s.restriction u.labels = u.clusters
  host : v ∈ s.clusters
  guest : u.labels ∈ s.clusters
  joint : u.labels ∪ v ∈ s.clusters

variable {r s : Tree}
theorem Plug.above (k : Plug t u v s) (l : r.leaves.Nodup)
    (d : Disjoint t.labels r.labels) (z : Disjoint r.labels u.labels) :
    Plug (.fork t r) u v (.fork s r) := by
  have j : Disjoint s.labels r.labels := by
    rw [k.labels];exact disjoint_union_left.mpr ⟨d,z.symm⟩
  have p : (Tree.fork s r).labels = (Tree.fork t r).labels ∪ u.labels := by
    rw [fork_labels,k.labels,fork_labels,union_right_comm]
  refine ⟨join_tree k.nodup l j,p,?_,?_,mem_insert_of_mem (mem_union.mpr (.inl k.host)),
    mem_insert_of_mem (mem_union.mpr (.inl k.guest)),mem_insert_of_mem (mem_union.mpr (.inl k.joint))⟩
  · rw [restrict_fork (by rw [p];exact subset_union_left) (Tree.nonempty _),fork_labels,
      restrict_contains subset_union_right,Tree.clusters]
    have eq : (t.labels ∪ r.labels) ∩ s.labels = t.labels := by
      rw [k.labels]
      ext x
      simp only [mem_inter,mem_union]
      have h : x ∈ r.labels → x ∈ u.labels → False := fun i => disjoint_left.mp z i
      tauto
    rw [← restricting s,eq,k.keep]
  have a := side_fork s.nonempty j
  have g : u.labels ⊆ s.labels := by rw [k.labels];exact subset_union_right
  have e := agree_cut (a.trans (@restrict_self s).symm) g
  exact e.trans k.extra

theorem Plug.commute {p : Tree} (k : Plug (.fork t r) u v (.fork s p)) :
    Plug (.fork r t) u v (.fork p s) := by
  obtain ⟨a,b,c⟩ := split_tree k.nodup
  refine ⟨join_tree b a c.symm,?_,?_,?_,?_,?_,?_⟩
  · rw [fork_labels,union_comm,← fork_labels,k.labels,fork_labels,fork_labels,union_comm t.labels]
  · rw [swap_rest,fork_labels,union_comm,← fork_labels,k.keep,fork_comm]
  · rw [swap_rest,k.extra]
  · rw [fork_comm];exact k.host
  · rw [fork_comm];exact k.guest
  rw [fork_comm];exact k.joint

theorem plug (h : t.leaves.Nodup) (g : u.leaves.Nodup)
    (d : Disjoint t.labels u.labels) (i : v ∈ t.clusters) : ∃ s, Plug t u v s := by
  induction t with
  | leaf x =>
    rw [Tree.clusters,mem_singleton] at i
    have l : v = (Tree.leaf x).labels := by rw [leaf_labels,i]
    rw [l]
    exact ⟨.fork _ _,join_tree h g d,fork_labels _ _,side_fork (Tree.nonempty _) d,
      side_other (Tree.nonempty _) d,mem_insert_of_mem (mem_union.mpr (.inl (at_root _))),
      mem_insert_of_mem (mem_union.mpr (.inr (at_root _))),by rw [union_comm];exact mem_insert_self _ _⟩
  | fork a b f e =>
    obtain ⟨l,r,m⟩ := split_tree h
    have j := d
    rw [fork_labels,disjoint_union_left] at j
    rw [Tree.clusters,mem_insert,mem_union] at i
    rcases i with i|i|i
    · rw [i,← fork_labels]
      exact ⟨.fork _ _,join_tree h g d,fork_labels _ _,side_fork (Tree.nonempty _) d,
        side_other (Tree.nonempty _) d,mem_insert_of_mem (mem_union.mpr (.inl (at_root _))),
        mem_insert_of_mem (mem_union.mpr (.inr (at_root _))),by rw [union_comm];exact mem_insert_self _ _⟩
    · obtain ⟨s,k⟩ := f l j.1 i
      exact ⟨_,k.above r m j.2⟩
    obtain ⟨s,k⟩ := e r j.2 i
    exact ⟨_,(k.above l m.symm j.1).commute⟩

end TransferRatio
