module
public import TransferRatio.Optimum
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem restrict_self : t.restriction t.labels = t.clusters := by
  ext v
  rw [restriction_mem]
  constructor
  · rintro ⟨_,w,i,rfl⟩
    rwa [inter_eq_left.mpr (below i)]
  intro i
  exact ⟨(occupied i).ne_empty,v,i,inter_eq_left.mpr (below i)⟩

theorem project (i : v ∈ t.clusters) (e : (v ∩ a).Nonempty) :
    v ∩ a ∈ t.restriction a :=
  restriction_mem.mpr ⟨e.ne_empty,v,i,rfl⟩

theorem subtrace (i : b ⊆ a) (m : v ∈ t.restriction a) (e : (v ∩ b).Nonempty) :
    v ∩ b ∈ t.restriction b := by
  obtain ⟨_,w,j,rfl⟩ := restriction_mem.mp m
  rw [inter_assoc,inter_eq_right.mpr i] at e ⊢
  exact project j e

theorem trace_lift (i : b ⊆ a) (m : v ∈ t.restriction b) :
    ∃ w ∈ t.restriction a, w ∩ b = v := by
  obtain ⟨ne,w,j,rfl⟩ := restriction_mem.mp m
  refine ⟨w ∩ a,project j ((ne_empty_iff_nonempty.mp ne).mono
    (inter_subset_inter (Subset.refl _) i)),?_⟩
  rw [inter_assoc,inter_eq_right.mpr i]

theorem agree_cut (s : t.restriction a = u.restriction a) (i : b ⊆ a) :
    t.restriction b = u.restriction b := by
  have aux (t u : Tree) (s : t.restriction a = u.restriction a) :
      t.restriction b ⊆ u.restriction b := by
    intro v j
    obtain ⟨w,k,rfl⟩ := trace_lift i j
    exact subtrace i (s ▸ k) (ne_empty_iff_nonempty.mp (restriction_mem.mp j).1)
  exact Subset.antisymm (aux t u s) (aux u t s.symm)

theorem nested_cut (h : t.leaves.Nodup) (i : v ∈ t.restriction a)
    (j : w ∈ t.restriction a) : v ⊆ w ∨ w ⊆ v ∨ Disjoint v w := by
  obtain ⟨_,x,m,rfl⟩ := restriction_mem.mp i
  obtain ⟨_,y,n,rfl⟩ := restriction_mem.mp j
  rcases nested h m n with z|z|z
  · exact .inl (inter_subset_inter z (Subset.refl _))
  · exact .inr (.inl (inter_subset_inter z (Subset.refl _)))
  exact .inr (.inr (z.mono inter_subset_left inter_subset_left))

theorem span_sub (i : a ⊆ b) (m : InSpan t a v) : InSpan t b v :=
  ⟨m.1,m.2.1.mono (inter_subset_inter (Subset.refl _) i),fun w j k => m.2.2 w j (i.trans k)⟩

theorem Apart.sub (h : Apart t a b) (i : c ⊆ a) (j : w ⊆ b) : Apart t c w :=
  fun v m n => h v (span_sub i m) (span_sub j n)

theorem Pair.sub (h : Pair t u a b) (i : c ⊆ a) (j : w ⊆ b) : Pair t u c w :=
  ⟨h.1.mono i j,h.2.1.sub i j,h.2.2.sub i j⟩

def Top (t : Tree) (b v : Block) :=
  v ∈ t.clusters ∧ b ⊆ v ∧ ∀ w ∈ t.clusters, b ⊆ w → v ⊆ w

theorem get_top (h : t.leaves.Nodup) (i : a.Nonempty) (j : a ⊆ t.labels) :
    ∃ v, Top t a v := by
  let p := t.clusters.filter (a ⊆ ·)
  obtain ⟨v,m,l⟩ := exists_min_image p card
    (show p.Nonempty from ⟨_,mem_filter.mpr ⟨at_root _,j⟩⟩)
  obtain ⟨q,k⟩ := mem_filter.mp m
  refine ⟨v,q,k,?_⟩
  intro w u d
  rcases nested h q u with z|z|z
  · exact z
  · exact (eq_of_subset_of_card_le z (l _ (mem_filter.mpr ⟨u,d⟩))).symm.subset
  obtain ⟨x,r⟩ := i
  exact (disjoint_left.mp z (k r) (d r)).elim

theorem Top.span (h : Top t a v) (i : a.Nonempty) : InSpan t a v :=
  ⟨h.1,by rw [inter_eq_right.mpr h.2.1];exact i,h.2.2⟩

theorem Top.avoid (h : Top t a v) (i : a.Nonempty) (g : Apart t a b)
    (l : Top t b w) (k : v ⊆ w) : Disjoint v b := by
  refine disjoint_left.mpr ?_
  intro x y z
  exact g v (h.span i) ⟨h.1,⟨x,mem_inter.mpr ⟨y,z⟩⟩,
    fun c j p => k.trans (l.2.2 _ j p)⟩

theorem Apart.symm (h : Apart t a b) : Apart t b a := fun v i j => h v j i

theorem Apart.separate (g : Apart t a b) (h : t.leaves.Nodup)
    (i : a.Nonempty) (j : b.Nonempty) (k : a ⊆ t.labels) (l : b ⊆ t.labels) :
    (∃ v ∈ t.clusters, a ⊆ v ∧ Disjoint v b) ∨
      (∃ v ∈ t.clusters, b ⊆ v ∧ Disjoint v a) := by
  obtain ⟨v,r⟩ := get_top h i k
  obtain ⟨w,s⟩ := get_top h j l
  rcases nested h r.1 s.1 with z|z|z
  · exact .inl ⟨_,r.1,r.2.1,r.avoid i g s z⟩
  · exact .inr ⟨_,s.1,s.2.1,s.avoid j g.symm r z⟩
  exact .inl ⟨_,r.1,r.2.1,z.mono_right s.2.1⟩

theorem apart_of_cut (m : v ∈ t.clusters) (k : a ⊆ v) (d : Disjoint v b) : Apart t a b := by
  intro w i j
  exact overlap j.2.1 (d.mono_left (i.2.2 _ m k))

theorem apart_of_trace (_l : a ⊆ c) (r : b ⊆ c) (m : v ∈ t.restriction c)
    (k : a ⊆ v) (d : Disjoint v b) : Apart t a b := by
  obtain ⟨_,w,j,rfl⟩ := restriction_mem.mp m
  exact apart_of_cut j (k.trans inter_subset_left)
    (disjoint_left.mpr fun _ i h => disjoint_left.mp d (mem_inter.mpr ⟨i,r h⟩) h)

theorem Apart.transfer (g : Apart t a b) (h : t.leaves.Nodup)
    (i : a.Nonempty) (j : b.Nonempty) (k : a ⊆ t.labels) (l : b ⊆ t.labels)
    (e : t.restriction c = u.restriction c) (s : a ⊆ c) (r : b ⊆ c) : Apart u a b := by
  have aux {a b : Block} (i : a.Nonempty) (s : a ⊆ c) (r : b ⊆ c)
      (w : ∃ v ∈ t.clusters, a ⊆ v ∧ Disjoint v b) : Apart u a b := by
    obtain ⟨v,m,y,z⟩ := w
    have x := subset_inter y s
    have q := project m (i.mono x)
    exact apart_of_trace s r (e ▸ q) x (z.mono_left inter_subset_left)
  exact (g.separate h i j k l).elim (aux i s r) (fun w => (aux j r s w).symm)

end TransferRatio
