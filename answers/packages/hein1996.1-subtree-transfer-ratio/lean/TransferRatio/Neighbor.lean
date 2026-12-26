module
public import TransferRatio.Pendant
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem below_disjoint (e : t.leaves.Nodup) (h : IsAF t u p)
    (i : b ∈ p) (j : c ∈ p) (ne : b ≠ c) (l : Top t b v) (r : Top t c w)
    (k : ¬ v ⊆ w) : Disjoint w b := by
  rcases nested e l.1 r.1 with y|y|y
  · exact (k y).elim
  · exact h.avoid j i ne.symm r l y
  exact y.symm.mono_right l.2.1

theorem under_parent (e : t.leaves.Nodup) (h : IsAF t u p)
    (i : b ∈ p) (j : c ∈ p) (_ne : b ≠ c) (l : Top t b v) (r : Top t c w)
    (y : v ⊆ w) (m : ∀ d ∈ p, b ≠ d → ∀ z, Top t d z → v ⊆ z → w.card ≤ z.card)
    (a1 : a ∈ p) (o : b ≠ a) (k : c ≠ a) : Apart t (b ∪ c) a := by
  obtain ⟨z,s⟩ := get_top e (h.ok a1) (h.sub a1)
  by_cases sub : w ⊆ z
  · exact apart_of_cut r.1 (union_subset (l.2.1.trans y) r.2.1) (h.avoid j a1 k r s sub)
  have q : ¬v ⊆ z := by
    intro x
    have g := m _ a1 o z s x
    rcases nested e r.1 s.1 with u|u|u
    · exact sub u
    · exact sub (eq_of_subset_of_card_le u g).symm.subset
    obtain ⟨b,f⟩ := h.ok i
    exact disjoint_left.mp u (y (l.2.1 f)) (x (l.2.1 f))
  have g := below_disjoint e h i a1 o l s q
  have f := below_disjoint e h j a1 k r s sub
  exact (apart_of_cut s.1 s.2.1 (disjoint_union_right.mpr ⟨g,f⟩)).symm

theorem choose_neighbor (ht : t.onTaxa n) (h : IsAF (t.mark n) u p)
    (i : b ∈ p) (f : n ∉ b) :
    ∃ c ∈ p, b ≠ c ∧ b ∈ (t.mark n).restriction (b ∪ c) ∧
      ∀ a ∈ p, b ≠ a → c ≠ a → Apart (t.mark n) (b ∪ c) a := by
  obtain ⟨v,l⟩ := get_top ht.marked (h.ok i) (h.sub i)
  have cut (c) (g : Disjoint v c) : b ∈ (t.mark n).restriction (b ∪ c) := by
    have e : v ∩ (b ∪ c) = b := by
      rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp g,
        inter_eq_right.mpr l.2.1,union_empty]
    exact restriction_mem.mpr ⟨(h.ok i).ne_empty,_,l.1,e⟩
  let parents := (t.mark n).clusters.filter fun w =>
    v ⊆ w ∧ ∃ c ∈ p, b ≠ c ∧ Top (t.mark n) c w
  by_cases g : parents.Nonempty
  · obtain ⟨w,k,r⟩ := exists_min_image parents card g
    obtain ⟨_,z,c,j,a,y⟩ := mem_filter.mp k
    exact ⟨_,j,a,cut _ (h.avoid i j a l y z),fun _ o =>
      under_parent ht.marked h i j a l y z
        (fun d m s w l k => r _ (mem_filter.mpr ⟨l.1,k,d,m,s,l⟩)) o⟩
  obtain ⟨c,j,y⟩ := h.cover (show n ∈ (t.mark n).labels by simp)
  have z : b ≠ c := fun w => f (w.symm ▸ y)
  have below_all (d) (k : d ∈ p) (m : b ≠ d) (w) (r : Top (t.mark n) d w) :
      ¬ v ⊆ w := fun x => g ⟨_,mem_filter.mpr ⟨r.1,x,_,k,m,r⟩⟩
  have ce : c = {n} := by
    obtain ⟨w,r⟩ := get_top ht.marked (h.ok j) (h.sub j)
    have q := r.2.1 y
    rcases marker_clusters.mp r.1 with k|k|k
    · exact (below_all c j z w r (k.symm ▸ (mark_labels t n ▸ below l.1))).elim
    · exact (ht.fresh (below k q)).elim
    exact Subset.antisymm (r.2.1.trans k.subset) (singleton_subset_iff.mpr y)
  have no : n ∉ v := fun y => ht.fresh (below_mark f l y)
  refine ⟨_,j,z,cut _ (by rw [ce]; exact disjoint_singleton_right.mpr no),?_⟩
  intro d k m x
  obtain ⟨w,r⟩ := get_top ht.marked (h.ok k) (h.sub k)
  have v1 := below_all d k m w r
  have na : n ∉ d := disjoint_left.mp (h.2.2.2 _ j _ k x).1 y
  have nw : n ∉ w := fun y => ht.fresh (below_mark na r y)
  have v2 := below_disjoint ht.marked h i k m l r v1
  have v3 : Disjoint w c := by rw [ce];exact disjoint_singleton_right.mpr nw
  exact (apart_of_cut r.1 r.2.1 (disjoint_union_right.mpr ⟨v2,v3⟩)).symm

end TransferRatio
