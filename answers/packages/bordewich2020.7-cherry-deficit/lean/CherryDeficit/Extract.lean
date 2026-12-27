module
public import CherryDeficit.Escape
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree
variable {ι : Type} [Fintype ι] {D : Diagram} {E : ι → ι → Prop}

theorem exposed_ranks {i : ι} (h : exposed D i) :
    D.order.idxOf 0 < D.order.idxOf (left i) ∧ D.order.idxOf 0 < D.order.idxOf (right i) := by
  have g := h.1
  simp only [first,pairTree,anchor] at g
  by_cases e : D.order.idxOf (left i) ≤ D.order.idxOf (right i) <;> simp [e] at g <;> omega

theorem arrow_row {i j : ι} {o : List ℕ}
    (pl : o.idxOf 0 < o.idxOf (left i)) (pr : o.idxOf 0 < o.idxOf (right i))
    (pj : o.idxOf 0 < o.idxOf (first o j)) (u : ℕ) :
    row o (arrow i j) u = (if 0 = u then [left i,first o j,right i] else [])
      ++ row o (pairTree j) u := by
  have e : anchor o (fork (leaf 0) (leaf (right i))) = 0 :=
    anchor_lt (a:=leaf 0) (b:=leaf (right i)) pr
  have h : o.idxOf (anchor o (fork (leaf 0) (leaf (right i)))) < o.idxOf (anchor o (pairTree j)) :=
    by rw [e];exact pj
  have g : o.idxOf (anchor o (fork (fork (leaf 0) (leaf (right i))) (pairTree j))) <
      o.idxOf (anchor o (leaf (left i))) := by rw [anchor_lt h,e];exact pl
  unfold arrow
  rw [row_lt g,row_lt h,row_lt (o:=o) (a:=leaf 0) (b:=leaf (right i)) pr]
  rw [anchor_lt h,e]
  by_cases eq : 0 = u <;> simp [eq,first]

theorem arrow_order (h : Valid (taxa ι) D) (test : displayTest E D)
    {i j : ι} (hi : exposed D i) (hj : exposed D j) (edge : E i j) :
    (D.slots 0).idxOf (left i) < (D.slots 0).idxOf (first D.order j) ∧
    (D.slots 0).idxOf (first D.order j) < (D.slots 0).idxOf (right i) := by
  have path := (test.2.2 i j edge).parts.1 0 ((valid_mem h).mpr (zero_mem _))
  obtain ⟨l,r⟩ := exposed_ranks hi
  rw [arrow_row l r hj.1,ite_eq_left rfl] at path
  have sub := (sublist_append_left ..).trans path
  have single : (D.slots 0).count (first D.order j) ≤ 1 :=
    exposed_once h test hj ((which D.order j).imp And.left And.left)
  have a : [left i,first D.order j] <+ [left i,first D.order j,right i] := by simp
  have b : [first D.order j,right i] <+ [left i,first D.order j,right i] :=
    sublist_cons_self ..
  exact ⟨ord_from_pair (a.trans sub) single,
    ord_from_pair (b.trans sub) (exposed_once h test hi (.inr rfl))⟩

theorem extract (E : ι → ι → Prop) (D : Diagram) (h : Valid (taxa (Copy ι)) D)
    (test : displayTest (parallel E) D) : twoAcyclic E := by
  obtain ⟨k,g⟩ := exposed_copy h test
  let red := fun (i : ι) => decide (first D.order (k,i) = left (k,i))
  let pos := fun v => ((D.slots 0).idxOf v : ℤ)
  refine ⟨red,fun i => if red i then pos (left (k,i)) else -pos (right (k,i)),?_⟩
  intro i j e same
  obtain ⟨a,b⟩ := arrow_order h test (g i) (g j) ⟨rfl,e⟩
  simp only [same]
  by_cases r : red j = true
  · have t : first D.order (k,j) = left (k,j) := of_decide_eq_true r
    rw [t] at a
    simpa [r,pos] using a
  have f : first D.order (k,j) = right (k,j) := by
    rcases which D.order (k,j) with left|right
    · exact (r (decide_eq_true left.1)).elim
    exact right.1
  rw [f] at b
  simpa [r,pos] using b

end CherryDeficit
