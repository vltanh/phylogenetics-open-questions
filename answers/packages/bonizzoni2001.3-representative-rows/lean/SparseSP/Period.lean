module
public import SparseSP.Defs
@[expose] public noncomputable section
namespace SparseSP
open Finset

theorem reset {A : Type} (x : ℕ → A) (a b r u v : ℕ)
    (mark : Marker x a b r) (band : u ≤ v+r ∧ v ≤ u+r)
    (same : ∀ i j, a ≤ i → i < b → a ≤ j → j < b → i+u = j+v → x i = x j) :
    u = v := by
  rcases lt_trichotomy u v with lo | eq | hi
  · exfalso
    apply mark (v-u) (by omega) (by omega)
    intro i ile h
    exact (same (i+(v-u)) i (by omega) h ile (by omega) (by omega)).symm
  · exact eq
  · exfalso
    apply mark (u-v) (by omega) (by omega)
    intro i ile h
    exact same i (i+(u-v)) ile (by omega) (by omega) h (by omega)

theorem transfer {A : Type} (x : ℕ → A) (a b p q : ℕ) (hp : 0 < p)
    (wide : a+1+p+q ≤ b) (full : Rep x a b p) (tail : Rep x (a+1) b q) :
    Rep x a b q := by
  intro i lo hi
  by_cases e : i = a
  · subst i
    have l := full a le_rfl (by omega)
    have r := full (a+q) (by omega) (by omega)
    have c := tail (a+p) (by omega) (by omega)
    rw [Nat.add_right_comm a p q] at c
    exact l.trans (c.trans r.symm)
  · exact tail i (by omega) hi

theorem extend_end {A : Type} (x : ℕ → A) (a b p q : ℕ) (hp : 0 < p)
    (wide : a+p+q ≤ b) (full : Rep x a (b+1) p) (head : Rep x a b q) :
    Rep x a (b+1) q := by
  intro i lo hi
  by_cases e : i+q = b
  · have l := full (i-p) (by omega) (by omega)
    have r := full (i-p+q) (by omega) (by omega)
    have c := head (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at l
    rw [show i-p+q+p = i+q by omega] at r
    exact l.symm.trans (c.trans r)
  · exact head i lo (by omega)

theorem slide {A : Type} (x : ℕ → A) (a b p q : ℕ)
    (wide : a+1+p+q ≤ b) (left : Least x a b p) (right : Least x (a+1) (b+1) q) :
    p = q := by
  apply le_antisymm
  · apply left.2.2 q right.1
    apply transfer x a b p q left.1 wide left.2.1
    exact fun i lo hi => right.2.1 i lo (by omega)
  · apply right.2.2 p left.1
    apply extend_end x (a+1) b q p right.1 (by omega) right.2.1
    exact fun i lo hi => left.2.1 i (by omega) hi

theorem run_period {A : Type} (x : ℕ → A) (a t r : ℕ) (f : ℕ → ℕ)
    (localP : ∀ j, j ≤ t → Least x (a+j) (a+j+2*r+1) (f j))
    (short : ∀ j, j ≤ t → f j ≤ r) :
    Rep x a (a+t+2*r+1) (f 0) ∧ f 0 = f t := by
  induction t with
  | zero => exact ⟨(localP 0 le_rfl).2.1,rfl⟩
  | succ t ih =>
    obtain ⟨prev,id⟩ := ih (fun j le => localP j (by omega)) (fun j le => short j (by omega))
    have lt := short t (by omega)
    have rt := short (t+1) le_rfl
    have last := localP (t+1) le_rfl
    have eq : f t = f (t+1) := slide x (a+t) (a+t+2*r+1) _ _ (by omega)
      (localP t (by omega)) (by
        convert last using 1; omega)
    refine ⟨?_,id.trans eq⟩
    intro i lo hi
    by_cases e : i+f 0 < a+t+2*r+1
    · exact prev i lo e
    · rw [id,eq] at *
      exact last.2.1 i (by omega) hi

theorem pack {A : Type} (x y z : List A) (p : ℕ) (first : x.length = p)
    (last : z.length = p) (per : Periodic (x ++ y ++ z) p) :
    x ++ y ++ z = y ++ z ++ z := by
  have len : (x ++ y ++ z).length = (y ++ z ++ z).length := by simp [first,last]; omega
  apply List.ext_getElem len
  intro i l r
  by_cases lo : i < y.length + p
  · have large : i+p < (x ++ y ++ z).length := by
      simp only [List.length_append,first,last]
      omega
    rw [per i l large]
    conv => lhs; simp only [List.append_assoc x y z]
    conv => lhs; rw [List.getElem_append_right (by omega)]
    conv => rhs; rw [List.getElem_append_left (by simp [last]; omega)]
    simp [first]
  · have left : (x++y).length ≤ i := by simp [first]; omega
    have right : (y++z).length ≤ i := by simp [last]; omega
    rw [List.getElem_append_right left,List.getElem_append_right right]
    simp [first,last,add_comm]

end SparseSP
