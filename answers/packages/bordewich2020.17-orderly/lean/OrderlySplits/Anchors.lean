module
public import OrderlySplits.Tips
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

structure Sep (F : System α) (x y : α) (S : Finset α) : Prop where
  side : hasSide F S
  left : x ∈ S
  right : y ∉ S

theorem Sep.flip (h : Sep F x y S) : Sep F y x Sᶜ :=
  ⟨h.side.other,mem_compl.mpr h.right,fun n => mem_compl.mp n h.left⟩

theorem Sep.ne (h : Sep F x y S) : x ≠ y := by
  intro e;exact h.right (e ▸ h.left)

structure Anchors (F : System α) (x y : α) : Prop where
  ind : independent F
  closed : Closed F
  rigid : NoSwap F x y
  edge : hasSide F ({x} ∪ {y})
  ne : x ≠ y
  tip : hasSide F {x}
  endTip : hasSide F {y}

theorem Anchors.rev (a : Anchors F x y) : Anchors F y x := by
  refine ⟨a.ind,a.closed,?_,by rw [union_comm];exact a.edge,a.ne.symm,a.endTip,a.tip⟩
  intro B C p h
  exact a.rigid (part_flip (part_turn p)) ⟨by rw [union_comm];exact h.1,h.2.2,h.2.1⟩

theorem basis.both (b : basis F) (o : Closed F) (l : 5 ≤ Fintype.card α) :
    ∃ x y : α, Anchors F x y := by
  obtain ⟨x,y,n,a⟩ := b.pair o (by omega)
  obtain ⟨R,t,h⟩ := b.cross (A := {x,y}) (by rw [card_pair n];decide)
    (by rw [card_compl,card_pair n];omega)
  have u : ({x,y} ∩ R = ({x} : Finset α) ∧ {x,y} ∩ Rᶜ = ({y} : Finset α)) ∨
      ({x,y} ∩ R = ({y} : Finset α) ∧ {x,y} ∩ Rᶜ = ({x} : Finset α)) := by
    obtain ⟨z,hz⟩ := card_pos.mp h.1
    obtain ⟨w,hw⟩ := card_pos.mp h.2.1
    simp only [mem_inter,mem_compl,mem_insert,mem_singleton] at hz hw
    by_cases e : x ∈ R
    · left;constructor <;> ext <;> simp only [mem_inter,mem_compl,mem_insert,mem_singleton] <;> grind
    right;constructor <;> ext <;> simp only [mem_inter,mem_compl,mem_insert,mem_singleton] <;> grind
  have v := h.grid
  have w := corners_of_missing o v (by rw [grid_row];exact a) (by rwa [grid_col])
  have i : hasSide F ({x} ∪ {y}) := by simpa using a
  suffices f : hasSide F {x} ∧ hasSide F {y} from
    ⟨x,y,b.2.1,o,b.noSwap o l x y,i,n,f.1,f.2⟩
  rcases u with ⟨s,z⟩|⟨s,z⟩ <;> rw [s,z] at v w
  · have c := w fun f => b.noSwap o l x y v
      ⟨i,by nth_rw 1 [← s];rw [grid_col];exact t,f⟩
    exact ⟨c.1,c.2.1⟩
  have c := w fun f => b.noSwap o l y x v
    ⟨by rw [union_comm];exact i,by nth_rw 1 [← s];rw [grid_col];exact t,f⟩
  exact ⟨c.2.1,c.1⟩

theorem Sep.partition (s : Sep F x y S) (i : (S.erase x).Nonempty)
    (j : (Sᶜ.erase y).Nonempty) : partition4 {x} {y} (S.erase x) (Sᶜ.erase y) := by
  have := s.left
  have := s.right
  refine ⟨by simp,by simp,i,j,?_,?_,?_,?_,?_,?_,?_⟩
  · ext;simp only [mem_erase,mem_union,mem_singleton,mem_compl,mem_univ];grind
  all_goals rw [disjoint_left];simp only [mem_erase,mem_singleton,mem_compl];grind

theorem Sep.restore (s : Sep F x y S) : {x} ∪ S.erase x = S := by
  rw [singleton_union,insert_erase s.left]

theorem Sep.project (s : Sep F x y S) (a : Anchors F x y) (i : (S.erase x).Nonempty) :
    hasSide F (S.erase x) := by
  by_cases j : (Sᶜ.erase y).Nonempty
  · have h := s.partition i j
    have k : hasSide F ({x} ∪ S.erase x) := by rw [s.restore];exact s.side
    exact (corners_of_missing a.closed h a.edge k (fun f => a.rigid h ⟨a.edge,k,f⟩)).2.2.1
  have w := s.flip.restore
  rw [not_nonempty_iff_eq_empty.mp j,union_empty] at w
  have e : S.erase x = ({x} ∪ {y})ᶜ := by
    rw [w];ext z;simp only [mem_erase,mem_singleton,mem_union,mem_compl];tauto
  rw [e];exact a.edge.other

end OrderlySplits
