module
public import TransferRatio.Joint
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem sibling (h : t.leaves.Nodup) (i : b ∈ t.clusters) (m : b ≠ t.labels) :
    ∃ z ∈ t.clusters, Disjoint b z ∧ b ∪ z ∈ t.clusters := by
  induction t with
  | leaf x =>
    simp [Tree.clusters] at i
    simp [i] at m
  | fork l r f g =>
    obtain ⟨a,c,d⟩ := split_tree h
    rw [fork_labels] at m
    rw [Tree.clusters,mem_insert,mem_union] at i
    rcases i with i|i|i
    · exact (m i).elim
    · by_cases y : b = l.labels
      · rw [y]
        exact ⟨_,mem_insert_of_mem (mem_union.mpr (.inr (at_root _))),d,mem_insert_self _ _⟩
      obtain ⟨w,j,k,t⟩ := f a i y
      exact ⟨w,mem_insert_of_mem (mem_union.mpr (.inl j)),k,mem_insert_of_mem (mem_union.mpr (.inl t))⟩
    by_cases y : b = r.labels
    · rw [y]
      exact ⟨_,mem_insert_of_mem (mem_union.mpr (.inl (at_root _))),d.symm,
        by rw [union_comm];exact mem_insert_self _ _⟩
    obtain ⟨w,j,k,t⟩ := g c i y
    exact ⟨w,mem_insert_of_mem (mem_union.mpr (.inr j)),k,mem_insert_of_mem (mem_union.mpr (.inr t))⟩

theorem joint_exists (h : t.leaves.Nodup) (i : b ∈ t.restriction (b ∪ c))
    (j : b ⊆ t.labels) (k : c ⊆ t.labels) (m : c.Nonempty) (d : Disjoint b c) :
    ∃ z, Joint t b c z := by
  obtain ⟨w,l,a,s⟩ := extract h (m.mono subset_union_right) (union_subset j k)
  have e : b ≠ w.labels := by
    obtain ⟨x,y⟩ := m
    intro g
    exact disjoint_left.mp d ((g.trans a).symm ▸ mem_union_right b y) y
  obtain ⟨z,q,p,r⟩ := sibling l (s.symm ▸ i) e
  have u : z ⊆ b ∪ c := (below q).trans a.subset
  have sub : z ⊆ c := fun _ y => (mem_union.mp (u y)).resolve_left (disjoint_left.mp p.symm y)
  exact ⟨z,h,d,sub,i,s ▸ q,s ▸ r⟩

theorem joint_fresh {z : Block} (k : Joint (t.mark n) b c z)
    (h : t.onTaxa n) (f : n ∉ b) (j : c ≠ {n}) (l : c ⊆ (t.mark n).labels) :
    n ∉ z := by
  intro i
  have y := k.sub i
  have sub : b ⊆ t.labels := by
    obtain ⟨_,v,m,r⟩ := restriction_mem.mp k.left
    intro x a
    have g := (below m) (mem_inter.mp (show x ∈ v ∩ (b ∪ c) from r.symm ▸ a)).1
    rw [mark_labels,mem_insert] at g
    exact g.resolve_left (fun w => f (w ▸ a))
  let w := t.labels ∩ (b ∪ c)
  obtain ⟨x,m⟩ := trace_nonempty k.left
  have e : b ⊆ w := subset_inter sub subset_union_left
  have r : w ∈ (t.mark n).restriction (b ∪ c) :=
    project (marker_clusters.mpr (.inr (.inl (at_root t)))) ⟨_,e m⟩
  have no : n ∉ w := fun a => h.fresh (mem_inter.mp a).1
  have g : w ⊆ b ∪ z := by
    rcases nested_cut k.ok r k.both with a|a|a
    · exact a
    · exact (no (a (mem_union_right _ i))).elim
    exact (disjoint_left.mp a (e m) (mem_union_left _ m)).elim
  have a : Disjoint w z := by
    rcases nested_cut k.ok r k.right with a|a|a
    · exact (disjoint_left.mp k.dis m (k.sub (a (e m)))).elim
    · exact (no (a i)).elim
    exact a
  apply j
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr y)
  intro v z
  have u := l z
  rw [mark_labels,mem_insert] at u
  rw [mem_singleton]
  by_contra q
  have r : v ∈ w := mem_inter.mpr ⟨u.resolve_left q,mem_union_right _ z⟩
  exact disjoint_left.mp a r ((mem_union.mp (g r)).resolve_left (disjoint_left.mp k.dis.symm z))

end TransferRatio
