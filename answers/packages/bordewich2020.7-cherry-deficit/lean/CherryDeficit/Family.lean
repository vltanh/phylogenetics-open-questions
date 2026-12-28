module
public import CherryDeficit.Ordered
@[expose] public noncomputable section
namespace CherryDeficit
open CherryDeficit.Tree List

variable {ι : Type} [Fintype ι]

@[simp] theorem indices_mem (i : ι) : i ∈ indices ι := by simp [indices]
theorem indices_nd (ι : Type) [Fintype ι] : (indices ι).Nodup := Finset.nodup_toList _
theorem l_inj : Function.Injective (left (ι:=ι)) := by
  intro i j h
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  unfold left at h
  omega

theorem r_inj : Function.Injective (right (ι:=ι)) :=
  fun _ _ h => l_inj (Nat.succ.inj h)

@[simp] theorem lr (i j : ι) : left i ≠ right j := by unfold right left; omega
@[simp] theorem rl (i j : ι) : right i ≠ left j := (lr _ _).symm
@[simp] theorem l0 (i : ι) : left i ≠ 0 := by unfold left; omega
@[simp] theorem l1 (i : ι) : left i ≠ 1 := by unfold left; omega
@[simp] theorem r0 (i : ι) : right i ≠ 0 := by unfold right; omega
@[simp] theorem r1 (i : ι) : right i ≠ 1 := by unfold right left; omega

@[simp] theorem zero_mem (ι : Type) [Fintype ι] : 0 ∈ taxa ι := by simp [taxa]
@[simp] theorem one_mem (ι : Type) [Fintype ι] : 1 ∈ taxa ι := by simp [taxa]
@[simp] theorem left_mem (i : ι) : left i ∈ taxa ι := by simp [taxa]
@[simp] theorem right_mem (i : ι) : right i ∈ taxa ι := by simp [taxa]

def first (o : List ℕ) (i : ι) := anchor o (pairTree i)
def second (o : List ℕ) (i : ι) :=
  if o.idxOf (left i) ≤ o.idxOf (right i) then right i else left i

theorem which (o : List ℕ) (i : ι) :
    (first o i = left i ∧ second o i = right i) ∨
    (first o i = right i ∧ second o i = left i) := by
  unfold first second pairTree
  simp only [anchor]
  by_cases h : o.idxOf (left i) ≤ o.idxOf (right i) <;> simp [h]

theorem first_inj (o : List ℕ) : Function.Injective (first (ι:=ι) o) := by
  intro i j e
  rcases which o i with a|a <;> rcases which o j with b|b <;> rw [a.1,b.1] at e
  · exact l_inj e
  · exact (lr _ _ e).elim
  · exact (rl _ _ e).elim
  exact r_inj e

@[simp] theorem first_ne (o : List ℕ) (i : ι) : first o i ≠ 0 := by
  rcases which o i with a|a <;> simp [a.1]

@[simp] theorem first_tax (o : List ℕ) (i : ι) : first o i ∈ taxa ι := by
  rcases which o i with a|a <;> simp [a.1]

end CherryDeficit
