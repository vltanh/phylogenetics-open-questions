module
public import TransferRatio.Sibling
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {z : Block} {r s : Tree}

theorem Top.transport (f : Top t z w) (n : z.Nonempty) (j : w ∈ u.clusters)
    (e : u.restriction t.labels = t.clusters) : Top u z w := by
  refine ⟨j,f.2.1,?_⟩
  intro v y m
  have k := subset_inter m (f.2.1.trans (below f.1))
  have d := project y (n.mono k)
  rw [e] at d
  exact (f.2.2 _ d k).trans inter_subset_left

theorem Top.mark (f : Top t z w) (m : z.Nonempty) (e : n ∉ z) :
    Top (t.mark n) z w := by
  refine ⟨marker_clusters.mpr (.inr (.inl f.1)),f.2.1,?_⟩
  intro v i j
  rcases marker_clusters.mp i with rfl|k|k
  · exact (below f.1).trans (subset_insert _ _)
  · exact f.2.2 v k j
  obtain ⟨a,l⟩ := m
  exact (e ((mem_singleton.mp (k ▸ j l : a ∈ ({n} : Block))) ▸ l)).elim

theorem Top.compute (f : Top t z w) (k : z ∈ t.restriction c) : w ∩ c = z := by
  have l := restricted_sub k
  obtain ⟨_,v,i,j⟩ := restriction_mem.mp k
  have e : z ⊆ v := j.symm.subset.trans inter_subset_left
  exact Subset.antisymm ((inter_subset_inter (f.2.2 _ i e) (Subset.refl _)).trans j.subset)
    (subset_inter f.2.1 l)

theorem Top.joint (f : Top t z w) (k : z ∈ t.restriction c) (h : t.leaves.Nodup)
    (i : b ∈ t.clusters) (j : b ∪ w ∈ t.clusters) (d : Disjoint b c) (q : Disjoint b w) :
    Joint t b c z := by
  have a := occupied i
  have e : w ∩ (b ∪ c) = z := by
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp q.symm,empty_union,f.compute k]
  have x : b ∩ (b ∪ c) = b := inter_eq_left.mpr subset_union_left
  refine ⟨h,d,restricted_sub k,restriction_mem.mpr ⟨a.ne_empty,b,i,x⟩,
    restriction_mem.mpr ⟨(trace_nonempty k).ne_empty,w,f.1,e⟩,?_⟩
  exact restriction_mem.mpr ⟨(a.mono subset_union_left).ne_empty,_,j,by
    rw [union_inter_distrib_right,x,e]⟩

theorem Top.preserve (f : Top t z w) (k : z.Nonempty) (s : z ⊆ c) (h : t.leaves.Nodup)
    (j : b ∪ w ∈ t.clusters) (q : Disjoint b w) (i : c ⊆ t.labels)
    (l : a ⊆ t.labels) (m : a.Nonempty) (d : Disjoint b a)
    (p : Apart t c a) : Apart t (b ∪ c) a := by
  obtain ⟨x,y⟩ := k
  rcases p.separate h ⟨_,s y⟩ m i l with ⟨v,g,o,r⟩|⟨v,g,o,r⟩
  · have u := f.2.2 _ g (s.trans o)
    rcases nested h j g with v1|v1|v1
    · exact apart_of_cut g (union_subset (subset_union_left.trans v1) o) r
    · exact apart_of_cut j (union_subset subset_union_left (o.trans v1))
        (disjoint_union_left.mpr ⟨d,r.mono_left u⟩)
    exact (disjoint_left.mp v1 (mem_union_right _ (f.2.1 y)) (o (s y))).elim
  have v1 : Disjoint v b := by
    by_contra z
    have y1 := ne_empty_iff_nonempty.mp (mt disjoint_iff_inter_eq_empty.mpr z)
    obtain ⟨y2,y3⟩ := y1
    obtain ⟨t1,t2⟩ := mem_inter.mp y3
    have t3 : v ⊆ b ∪ w := by
      rcases nested h g j with f1|f1|f1
      · exact f1
      · exact (disjoint_left.mp r (f1 (mem_union_right _ (f.2.1 y))) (s y)).elim
      exact (disjoint_left.mp f1 t1 (mem_union_left _ t2)).elim
    obtain ⟨y4,y5⟩ := m
    have t4 := (mem_union.mp (t3 (o y5))).resolve_left (disjoint_left.mp d.symm y5)
    rcases nested h g f.1 with f1|f1|f1
    · exact disjoint_left.mp q t2 (f1 t1)
    · exact disjoint_left.mp r (f1 (f.2.1 y)) (s y)
    exact disjoint_left.mp f1 (o y5) t4
  exact (apart_of_cut g o (disjoint_union_right.mpr ⟨v1,r⟩)).symm

end TransferRatio
