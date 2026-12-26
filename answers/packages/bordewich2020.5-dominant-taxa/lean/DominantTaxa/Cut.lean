module
public import DominantTaxa.Wing
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {O : Nodes}

namespace Wing
variable (seg : Wing V W E r v)
include seg

theorem uniform_below (d : directed E) (g : source V E r)
    (t : cutColor V E r s H) (j : b ∈ V \ W) (m : H b)
    (i : a ∈ insert v W) : H a ↔ H v := by
  have y := ((seg.upFlow g d t.1).start d j m).1
  exact ⟨seg.outside d t.1 (mem_sdiff.mp y).2 i,fun x => by
    by_contra n
    exact seg.outside d t.2 seg.left i n x⟩

theorem keep_below (d : directed E) (m : carrier V E r X O L) (u : O ⊆ X)
    (l : ∀ a ∈ X, L a ∈ insert v W) :
    carrier (insert v W) E v X O L := by
  refine ⟨⟨mem_insert_self _ _,seg.belowFlow m.origin.2⟩,l,?_⟩
  intro z a
  obtain ⟨s,H,p,g⟩ := m.showOut _ a
  have y := seg.outside d p.2 seg.left (l _ (u a)) (fun x => (g _ (u a)).mp x rfl)
  refine ⟨s,H,⟨?_,seg.belowFlow p.2⟩,g⟩
  intro i j t q
  have b := (mem_insert.mp j).resolve_left (fun f => y (f ▸ t))
  obtain ⟨x,k,e,j⟩ := p.1 _ (seg.part b) t q
  exact ⟨x,seg.down k b e,e,j⟩

theorem keep_above (d : directed E) (m : carrier V E r X O L)
    (n : X.card = 3) (l : 1 < O.card) (u : O ⊆ X)
    (i : a ∈ X) (j : L a ∉ insert v W) :
    carrier (V \ W) E r X O (fun i => if L i ∈ W then v else L i) := by
  have ja : L a ∈ V \ W := mem_sdiff.mpr ⟨m.present _ i,fun y => j (mem_insert_of_mem y)⟩
  have aux (z) (f : z ∈ O) : ∃ b ∈ X, L b ∈ V \ W ∧ b ≠ z := by
    by_cases y : a = z
    case neg => exact ⟨a,i,ja,y⟩
    subst z
    obtain ⟨x,x1,c,c1,ne⟩ := one_lt_card.mp l
    have h : ∃ x ∈ O, a ≠ x := by
      by_cases k : a = x
      · exact ⟨c,c1,k.symm ▸ ne⟩
      exact ⟨x,x1,k⟩
    obtain ⟨b,t,e⟩ := h
    obtain ⟨z,w,g,h⟩ := other_label n.ge a b
    by_cases bw : L b ∈ W
    case neg => exact ⟨b,u t,mem_sdiff.mpr ⟨m.present _ (u t),bw⟩,Ne.symm e⟩
    by_cases zw : L z ∈ W
    case neg => exact ⟨z,w,mem_sdiff.mpr ⟨m.present _ w,zw⟩,g⟩
    obtain ⟨s,H,p,k⟩ := m.showOut b t
    have r (x) (v : L x ∈ W) :=
      seg.uniform_below d m.origin p ja ((k a i).mpr e) (mem_insert_of_mem v)
    have y := (r b bw).mpr ((r z zw).mp ((k _ w).mpr h))
    exact ((k _ (u t)).mp y rfl).elim
  refine ⟨⟨mem_sdiff.mpr ⟨m.origin.1,seg.left⟩,seg.upFlow m.origin d m.origin.2⟩,?_,?_⟩
  · intro i x
    split
    · exact mem_sdiff.mpr ⟨seg.point,seg.right⟩
    next k => exact mem_sdiff.mpr ⟨m.present _ x,k⟩
  intro z f
  obtain ⟨b,t,e,h⟩ := aux _ f
  obtain ⟨s,H,p,k⟩ := m.showOut _ f
  refine ⟨s,H,⟨seg.upFlow m.origin d p.1,seg.upFlow m.origin d p.2⟩,?_⟩
  intro x y
  split
  next g => exact (seg.uniform_below d m.origin p e ((k _ t).mpr h)
    (mem_insert_of_mem g)).symm.trans (k _ y)
  exact k _ y

end Wing
end DominantTaxa
