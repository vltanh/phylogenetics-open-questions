module
public import TransferRatio.Trace
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


def Side (v a : Block) := a ⊆ v ∨ Disjoint v a

theorem crosses (h : t.leaves.Nodup) (i : v ∈ t.clusters) (y : ¬ Side v b) :
    InSpan t b v := by
  have j : ¬ Disjoint v b := fun s => y (.inr s)
  have k := ne_empty_iff_nonempty.mp (mt disjoint_iff_inter_eq_empty.mpr j)
  exact (span_or_cover h i k).resolve_right (fun s => y (.inl s))

theorem IsAF.single_cut (g : IsAF t u p) (h : u.leaves.Nodup) (i : v ∈ u.clusters) :
    ∃ q, IsAF t u q ∧ q.card ≤ p.card+1 ∧ ∀ a ∈ q, Side v a := by
  by_cases z : ∀ a ∈ p, Side v a
  · exact ⟨p,g,by omega,z⟩
  push Not at z
  obtain ⟨a,m,e⟩ := z
  let L := a ∩ v
  let R := a \ v
  let q := insert L (insert R (p.erase a))
  have left : L.Nonempty := by
    have j : ¬ Disjoint a v := fun s => e (.inr s.symm)
    exact ne_empty_iff_nonempty.mp (mt disjoint_iff_inter_eq_empty.mpr j)
  have right : R.Nonempty := sdiff_nonempty.mpr (fun k => e (.inl k))
  have l : L ⊆ a := inter_subset_left
  have r : R ⊆ a := sdiff_subset
  have t1 : L ⊆ v := inter_subset_right
  have t2 : Disjoint v R := disjoint_sdiff
  have o := apart_of_cut i t1 t2
  have j : Pair t u L R := ⟨t2.mono_left t1,
    o.transfer h left right (l.trans (g.symm.sub m)) (r.trans (g.symm.sub m))
      (g.symm.2.2.1 _ m).2 l r,o⟩
  have sub (c) (s : c ∈ q) : c = L ∨ c = R ∨ c ≠ a ∧ c ∈ p := by
    simpa only [q,mem_insert,mem_erase] using s
  have aux (c) (s : c ∈ q) : c.Nonempty ∧ ∃ d ∈ p, c ⊆ d := by
    rcases sub c s with w|w|⟨_,w⟩
    · exact w.symm ▸ (show L.Nonempty ∧ ∃ d ∈ p, L ⊆ d from ⟨left,a,m,l⟩)
    · exact w.symm ▸ (show R.Nonempty ∧ ∃ d ∈ p, R ⊆ d from ⟨right,a,m,r⟩)
    exact ⟨g.ok w,c,w,Subset.refl _⟩
  refine ⟨q,⟨g.1,?_,?_,?_⟩,?_,?_⟩
  · have x : L ∪ R = a := by
      ext y
      simp only [L,R,mem_union,mem_inter,mem_sdiff]
      tauto
    unfold q
    rw [biUnion_insert,biUnion_insert,id_eq,id_eq,← union_assoc,x,← id_eq a,
      ← biUnion_insert,id_eq,insert_erase m,g.2.1]
  · intro c s
    obtain ⟨non,d,f,y⟩ := aux c s
    exact ⟨non,agree_cut (g.2.2.1 _ f).2 y⟩
  · intro c s d w ne
    rcases sub c s with z|z|⟨k,y⟩ <;> rcases sub d w with v1|v1|⟨k1,y1⟩
    · exact (ne (z.trans v1.symm)).elim
    · rw [z,v1]; exact j
    · rw [z]; exact Pair.sub (g.2.2.2 a m d y1 k1.symm) l (Subset.refl _)
    · rw [z,v1];exact j.symm
    · exact (ne (z.trans v1.symm)).elim
    · rw [z];exact Pair.sub (g.2.2.2 a m d y1 k1.symm) r (Subset.refl _)
    · rw [v1];exact Pair.sub (g.2.2.2 c y a m k) (Subset.refl _) l
    · rw [v1];exact Pair.sub (g.2.2.2 c y a m k) (Subset.refl _) r
    exact g.2.2.2 c y d y1 ne
  · have x := card_insert_le L (insert R (p.erase a))
    have y := card_insert_le R (p.erase a)
    have z := card_erase_add_one m
    unfold q
    omega
  intro c s
  rcases sub c s with z|z|⟨k,y⟩
  · rw [z];exact .inl t1
  · rw [z];exact .inr t2
  by_contra x
  exact (g.2.2.2 c y a m k).2.2 _ (crosses h i x) (crosses h i e)

end TransferRatio
