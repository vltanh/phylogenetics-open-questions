module
public import CherryDeficit.Family
@[expose] public noncomputable section
namespace CherryDeficit
open CherryDeficit.Tree List

def arc (o : List ℕ) (a b : Tree) : Edge :=
  let x := anchor o a
  let y := anchor o b
  if o.idxOf x < o.idxOf y then (x,y) else (y,x)

variable {o : List ℕ} {a b t : Tree} {v w : ℕ} {D : Diagram}

theorem row_fork (o : List ℕ) (a b : Tree) (v : ℕ) :
    row o (fork a b) v =
      (if (arc o a b).1 = v then [(arc o a b).2] else []) ++ row o a v ++ row o b v := by
  unfold row
  rw [show forkLabels o (fork a b) = arc o a b :: (forkLabels o a ++ forkLabels o b) from rfl,
    filter_cons]
  by_cases h : (arc o a b).1 = v <;> simp [h]

theorem row_lt (h : o.idxOf (anchor o a) < o.idxOf (anchor o b)) (v : ℕ) :
    row o (fork a b) v =
      (if anchor o a = v then [anchor o b] else []) ++ row o a v ++ row o b v := by
  rw [row_fork];simp [arc,h]

@[simp] theorem row_leaf (o : List ℕ) (x v : ℕ) : row o (leaf x) v = [] := by simp [row,forkLabels]
@[simp] theorem anchor_leaf (o : List ℕ) (x : ℕ) : anchor o (leaf x) = x := rfl

theorem anchor_lt (h : o.idxOf (anchor o a) < o.idxOf (anchor o b)) :
    anchor o (fork a b) = anchor o a := by simp [anchor,h.le]

theorem anchor_mem (o : List ℕ) (t : Tree) : anchor o t ∈ labels t := by
  induction t with
  | leaf => simp [labels]
  | fork a b ih ij =>
    simp only [anchor,labels,mem_append]; split
    · exact .inl ih
    exact .inr ij

theorem arc_mem (o : List ℕ) (a b : Tree) :
    (arc o a b).1 ∈ labels (fork a b) ∧ (arc o a b).2 ∈ labels (fork a b) := by
  have := anchor_mem o a
  have := anchor_mem o b
  simp only [arc,labels,mem_append];split <;> simp [*]

theorem row_mem (h : w ∈ row o t v) : v ∈ labels t ∧ w ∈ labels t := by
  induction t with
  | leaf => simp at h
  | fork a b ih ij =>
    rw [row_fork,mem_append,mem_append] at h
    rcases h with (g|g)|g
    · split at g
      next eq =>
        obtain rfl := mem_singleton.mp g
        rw [←eq]
        exact arc_mem _ _ _
      simp at g
    · simp [labels,(ih g).1,(ih g).2]
    simp [labels,(ij g).1,(ij g).2]

theorem row_absent (h : v ∉ labels t) (o) : row o t v = [] :=
  eq_nil_iff_forall_not_mem.mpr fun _ m => h (row_mem m).1

theorem Matches.parts (h : Matches D (fork a b)) : Matches D a ∧ Matches D b := by
  constructor
  · intro u hu
    have s := h u hu
    rw [row_fork] at s
    exact ((sublist_append_right ..).trans (sublist_append_left ..)).trans s
  intro u hu
  have s := h u hu
  rw [row_fork] at s
  exact (sublist_append_right ..).trans s

theorem incoming (t : Tree) (o : List ℕ) (m : ∀ x ∈ labels t, x ∈ o)
    {y} (hy : y ∈ labels t) (ne : y ≠ anchor o t) : ∃ v, y ∈ row o t v := by
  induction t with
  | leaf => simp [labels] at hy; exact (ne hy).elim
  | fork a b ih ij =>
    have ma : ∀ x ∈ labels a, x ∈ o := fun x h => m x (mem_append_left _ h)
    have mb : ∀ x ∈ labels b, x ∈ o := fun x h => m x (mem_append_right _ h)
    have found : y = (arc o a b).2 → ∃ v, y ∈ row o (fork a b) v := by
      rintro rfl
      exact ⟨(arc o a b).1,by simp [row_fork]⟩
    rcases mem_append.mp hy with ha|hb
    · by_cases e : y = anchor o a
      · apply found
        simp only [anchor] at ne
        simp only [arc]
        split
        next p => exact (ne (by rw [ite_eq_left p.le]; exact e)).elim
        exact e
      obtain ⟨v,h⟩ := ih ma ha e
      exact ⟨v,by simp [row_fork,h]⟩
    by_cases e : y = anchor o b
    · apply found
      simp only [anchor] at ne
      simp only [arc]
      split
      · exact e
      next p =>
        rcases (le_of_not_gt p).eq_or_lt with eq|lt
        · exact e.trans ((idxOf_inj (ma _ (anchor_mem o a))).mp eq.symm).symm
        exact (ne (by rw [ite_eq_right lt.not_ge];exact e)).elim
    obtain ⟨v,h⟩ := ij mb hb e
    exact ⟨v,by simp [row_fork,h]⟩

end CherryDeficit
