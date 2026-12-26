module
public import CherryDeficit.Val
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree
variable {ι : Type} [Fintype ι] (c : ι → Bool) (r : ι → ℤ)

theorem chosen (i : ι) : anchor (build c r).order (pairTree i) = early c i ∧
    arc (build c r).order (leaf (left i)) (leaf (right i)) = (early c i,late c i) := by
  have h := rises c r i i
  by_cases e : c i
  · simp only [early,late,ite_eq_left e] at h
    simp [pairTree,anchor,arc,early,late,e,h,h.le]
  simp only [early,late,ite_eq_right e] at h
  simp [pairTree,anchor,arc,early,late,e,h.not_ge,h.not_gt]

theorem pair_row (i : ι) (v : ℕ) :
    row (build c r).order (pairTree i) v =
      if early c i = v then [late c i] else [] := by
  rw [pairTree,row_fork,(chosen c r i).2];simp

theorem pend_anchor (s : List ι) : anchor (build c r).order (pendants s) = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [pendants,anchor,ih,(chosen c r i).1]
    exact ite_eq_left (one_up c r (e0 c i) (e1 c i)).le

theorem pend_row (s : List ι) (v : ℕ) :
    row (build c r).order (pendants s) v =
      (if 1 = v then s.map (early c) else []) ++
        ((s.filter fun i => early c i == v).reverse.map (late c)) := by
  induction s with
  | nil => simp [pendants]
  | cons i s ih =>
    have h : (build c r).order.idxOf (anchor (build c r).order (pendants s)) <
        (build c r).order.idxOf (anchor (build c r).order (pairTree i)) := by
      rw [pend_anchor,(chosen c r i).1];exact one_up c r (e0 c i) (e1 c i)
    rw [pendants,row_lt h,ih,pair_row,pend_anchor,(chosen c r i).1]
    by_cases e : 1 = v
    · subst v; simp
    by_cases f : early c i = v <;> simp [f,e]

theorem pend_aux {s : List ι} (sub : s <+ indices ι) (v : ℕ) (nz : v ≠ 1)
    (m : row (build c r).order (pendants s) v ≠ []) :
    ∃ i ∈ s, v = early c i ∧ row (build c r).order (pendants s) v = [late c i] := by
  rw [pend_row,ite_eq_right (Ne.symm nz),nil_append] at m ⊢
  have ne : (s.filter fun i => early c i == v) ≠ [] := fun e => m (by rw [e];rfl)
  obtain ⟨i,hi⟩ := exists_mem_of_ne_nil _ ne
  obtain ⟨a,b⟩ := mem_filter.mp hi
  have nd := ((indices_nd ι).sublist sub).filter fun i => early c i == v
  have one : s.filter (fun i => early c i == v) = [i] := by
    have aux (j) (h : j ∈ s.filter fun i => early c i == v) : j = i :=
      e_inj c ((eq_of_beq (mem_filter.mp h).2).trans (eq_of_beq b).symm)
    generalize e : s.filter (fun i => early c i == v) = l at aux hi nd ⊢
    cases l with
    | nil => simp at hi
    | cons j l =>
      obtain rfl := aux j (mem_cons_self ..)
      have z : l = [] := eq_nil_iff_forall_not_mem.mpr fun a ma =>
        (nodup_cons.mp nd).1 ((aux a (mem_cons_of_mem _ ma)) ▸ ma)
      rw [z]
  exact ⟨i,a,(eq_of_beq b).symm,by rw [one]; rfl⟩

end CherryDeficit
