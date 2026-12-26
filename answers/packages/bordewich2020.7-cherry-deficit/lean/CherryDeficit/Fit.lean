module
public import CherryDeficit.Side
@[expose] public noncomputable section
namespace CherryDeficit
open CherryDeficit.Tree List
variable {ι : Type} [Fintype ι] (c : ι → Bool) (r : ι → ℤ)

theorem both_sides {s : List ι} {t : Tree} (sub : s <+ indices ι)
    (anc : anchor (build c r).order t = 0)
    (root : row (build c r).order t 0 <+ topSlots c r)
    (rest : ∀ v, v ≠ 0 → row (build c r).order t v ≠ [] →
      ∃ i ∉ s, v = early c i ∧ row (build c r).order t v = [late c i]) :
    Matches (build c r) (fork t (pendants s)) := by
  intro v _
  have lt : (build c r).order.idxOf (anchor (build c r).order t) <
      (build c r).order.idxOf (anchor (build c r).order (pendants s)) := by
    rw [anc,pend_anchor]; exact zero_up c r (by decide)
  rw [row_lt lt,anc,pend_anchor]
  by_cases z : v = 0
  · subst v
    have h : row (build c r).order (pendants s) 0 = [] := by simp [pend_row]
    rw [h,xs,ite_eq_left rfl,append_nil]
    exact (root.cons_cons 1).cons 1
  rw [ite_eq_right (Ne.symm z),nil_append]
  by_cases x : row (build c r).order t v = []
  · rw [x,nil_append]
    by_cases e : v = 1
    · subst v
      have no : (s.filter fun i => early c i == 1) = [] := by
        apply eq_nil_iff_forall_not_mem.mpr; simp
      simpa [pend_row,no] using sub.map (early c)
    by_cases y : row (build c r).order (pendants s) v = []
    · rw [y];exact nil_sublist _
    obtain ⟨i,_,rfl,h⟩ := pend_aux c r sub v e y
    rw [h,eslots]
  obtain ⟨i,m,rfl,u⟩ := rest v z x
  have y : row (build c r).order (pendants s) (early c i) = [] := by
    by_contra no
    obtain ⟨j,hj,e,_⟩ := pend_aux c r sub _ (e1 c i) no
    exact m ((e_inj c e).symm ▸ hj)
  rw [u,y,append_nil,eslots]

theorem a_slots (i : ι) : left i ∈ (blue c ++ byScore (red c) r).map left :=
  mem_map.mpr ⟨i,(orders c (Perm.refl _) (byScore_perm _ r)).2 i,rfl⟩

theorem b_slots (i : ι) : right i ∈ ((byScore (blue c) r).reverse ++ red c).map right :=
  mem_map.mpr ⟨i,(orders c ((reverse_perm _).trans (byScore_perm _ r)) (Perm.refl _)).2 i,rfl⟩

theorem slot_triple {i j : ι} (h : c i = c j → r i < r j) :
    [left i,early c j,right i] <+ topSlots c r := by
  classical
  by_cases e : c j
  · rw [early,ite_eq_left e]
    refine Sublist.append (Sublist.map left (l₁:=[i,j]) ?_) (singleton_sublist.mpr (b_slots c r i))
    have m : j ∈ red c := by simp [red,e]
    by_cases f : c i
    · exact (index_order (by simp [red,f]) m (h (f.trans e.symm))).trans (sublist_append_right ..)
    exact (singleton_sublist.mpr (by simp [blue,f])).append (singleton_sublist.mpr
      ((byScore_perm _ _).mem_iff.mpr m))
  rw [early,ite_eq_right e]
  apply Sublist.append (singleton_sublist.mpr (a_slots c r i))
  refine Sublist.map right (l₁:=[j,i]) ?_
  have m : j ∈ blue c := by simp [blue,e]
  by_cases f : c i
  · exact (singleton_sublist.mpr (mem_reverse.mpr ((byScore_perm _ _).mem_iff.mpr m))).append
      (singleton_sublist.mpr (by simp [red,f]))
  have z := index_order (by simp [blue,f]) m (h (by simp [Bool.eq_false_iff.mpr f,Bool.eq_false_iff.mpr e]))
  exact z.reverse.trans (sublist_append_left ..)

theorem check_drawing {E : ι → ι → Prop}
    (h : ∀ i j, E i j → c i = c j → r i < r j) : displayTest E (build c r) := by
  classical
  have first0 (i : ι) : 0 ≠ early c i := Ne.symm (e0 c i)
  have drop (s : List ι) (i : ι) : s.erase i <+ s := erase_sublist ..
  have in_pair (i : ι) :
      (build c r).order.idxOf (anchor (build c r).order (leaf 0)) <
      (build c r).order.idxOf (anchor (build c r).order (pairTree i)) := by
    rw [(chosen c r i).1];exact zero_up c r (e0 c i)
  have p (i : ι) : anchor (build c r).order (fork (leaf 0) (leaf (right i))) = 0 :=
    anchor_lt (a:=leaf 0) (b:=leaf (right i)) (zero_up c r (r0 i))
  refine ⟨both_sides c r (s:=indices ι) (t:=leaf 0) (Sublist.refl _) rfl (by simp) (by simp),?_,?_⟩
  · intro i
    have gap := (indices_nd ι).not_mem_erase (a:=i)
    constructor
    · apply both_sides c r (drop ..) (anchor_lt (in_pair i))
      · rw [row_lt (in_pair i),(chosen c r i).1,pair_row]
        by_cases g : c i <;> simp [(slots_order c r).2,early,g]
      intro v z n
      simp [row_lt (in_pair i),pair_row,Ne.symm z] at n
      subst v
      exact ⟨i,gap,rfl,by simp [row_lt (in_pair i),pair_row,first0]⟩
    have l : (build c r).order.idxOf (anchor (build c r).order (fork (leaf 0) (leaf (right i)))) <
        (build c r).order.idxOf (anchor (build c r).order (leaf (left i))) := by
      rw [p]; exact zero_up c r (l0 i)
    have q : (build c r).order.idxOf (anchor (build c r).order (leaf 0)) <
        (build c r).order.idxOf (anchor (build c r).order (leaf (right i))) := zero_up c r (r0 i)
    apply both_sides c r (drop ..) ((anchor_lt l).trans (p i))
    · simp only [row_lt l,p,row_lt q,anchor_leaf,row_leaf,ite_true,append_nil,singleton_append]
      exact (singleton_sublist.mpr (a_slots c r i)).append (singleton_sublist.mpr (b_slots c r i))
    intro v z n
    simp [row_lt l,p,row_lt q,Ne.symm z] at n
  intro i j e
  have g : (build c r).order.idxOf (anchor (build c r).order (fork (leaf 0) (leaf (right i)))) <
      (build c r).order.idxOf (anchor (build c r).order (pairTree j)) := by
    rw [p];exact in_pair j
  have f := (anchor_lt g).trans (p i)
  have a := arrow_row (zero_up c r (l0 i)) (zero_up c r (r0 i))
    (zero_up c r (first_ne (build c r).order j))
  apply both_sides c r ((drop _ j).trans (drop _ i))
  · rw [arrow,anchor,f]
    exact ite_eq_left (zero_up c r (l0 i)).le
  · simpa [a,first,(chosen c r j).1,pair_row] using slot_triple c r (h i j e)
  intro v z n
  simp [a,pair_row,Ne.symm z] at n
  subst v
  exact ⟨j,((indices_nd ι).erase _).not_mem_erase,rfl,by simp [a,pair_row,first0]⟩

end CherryDeficit
