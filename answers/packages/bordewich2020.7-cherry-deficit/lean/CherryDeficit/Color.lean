module
public import CherryDeficit.Defs
@[expose] public noncomputable section
namespace CherryDeficit

variable {V C : Type}

theorem no_loop (f : Formula V C) (v : Node V C) : ¬circuit f v v := by
  rcases v with ⟨⟨v,b⟩⟩|⟨k,i⟩
  · cases b <;> simp [circuit,negHub]
  · simp [circuit]

theorem rotate4 (c : Fin 4 → Bool) (h : ∃ i, c i ≠ c 0) :
    ∃ r : Fin 4 → ℤ, ∀ i, c i = c (i+1) → r i < r (i+1) := by
  obtain ⟨i,hi⟩ := h
  have edge : ∃ j : Fin 4, c j ≠ c (j+1) := by
    by_contra! z
    have a : c 0 = c 1 := z 0
    have b : c 1 = c 2 := z 1
    have d : c 2 = c 3 := z 2
    apply hi
    fin_cases i
    · rfl
    · exact a.symm
    · exact (a.trans b).symm
    · exact (a.trans (b.trans d)).symm
  obtain ⟨j,diff⟩ := edge
  refine ⟨fun t => ((t.val+3-j.val)%4 : ℕ),fun t same => ?_⟩
  have ne : t ≠ j := fun e => diff (e ▸ same)
  fin_cases t <;> fin_cases j <;> first | decide | exact False.elim (ne rfl)

theorem agree {x y z : Bool} (h : x ≠ z) (g : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem circuit_iff (f : Formula V C) : sat f ↔ twoAcyclic (circuit f) := by
  constructor
  · rintro ⟨w,h⟩
    let color := fun a : Hub V => decide (a.1.elim false w = a.2)
    have flip (a) : color (negHub a) = !color a := by
      simp only [color,negHub]; cases a.1.elim false w <;> cases a.2 <;> rfl
    let c := fun k i => color (literal f k i)
    have ok (k) : ∃ i, c k i ≠ c k 0 := by
      obtain ⟨i,hi⟩ := h k
      exact ⟨i.succ,by simp [c,color,literal,hi]⟩
    choose r rise using fun k => rotate4 (c k) (ok k)
    refine ⟨Sum.elim color (Function.uncurry c), Sum.elim (fun _ => 0) (Function.uncurry r),?_⟩
    rintro (a|⟨k,i⟩) (b|⟨l,j⟩) arc same
    all_goals simp only [circuit] at arc
    · subst b; simp [flip] at same
    · subst a; simp [flip,c] at same
    · subst b; simp [flip,c] at same
    obtain ⟨rfl,rfl⟩ := arc
    exact rise k i same
  rintro ⟨c,r,rise⟩
  have opp (h : Hub V) : c (.inl h) ≠ c (.inl (negHub h)) := by
    intro e
    exact (rise _ _ (by simp [circuit]) e).not_gt (rise _ _ (by simp [circuit,negHub]) e.symm)
  have occ (k i) : c (.inr (k,i)) = c (.inl (literal f k i)) := by
    have a := opp (literal f k i)
    have b : c (.inr (k,i)) ≠ c (.inl (negHub (literal f k i))) := by
      intro e
      exact (rise _ _ (by simp [circuit]) e).not_gt (rise _ _ (by simp [circuit]) e.symm)
    exact agree b a
  let base := c (.inl (none,true))
  let w := fun v => decide (c (.inl (some v,true)) ≠ base)
  refine ⟨w,fun k => ?_⟩
  by_contra! bad
  have same (i) : c (.inr (k,i)) = base := by
    rw [occ]
    induction i using Fin.cases with
    | zero => simp [literal,base]
    | succ i =>
      have a := bad i
      have b := opp (some (f k i).1,true)
      simp [negHub] at b
      simp only [literal,Fin.cases_succ]
      simp only [w] at a
      cases h : (f k i).2 <;> rw [h] at a
      · exact agree (Ne.symm b) (Ne.symm (of_decide_eq_true (Bool.eq_true_of_not_eq_false a)))
      · simp at a; exact a
  have inc (i : Fin 4) : r (.inr (k,i)) < r (.inr (k,i+1)) :=
    rise _ _ (by simp [circuit]) (by rw [same,same])
  exact (lt_irrefl _ ((inc 0).trans ((inc 1).trans ((inc 2).trans (inc 3)))))

end CherryDeficit
