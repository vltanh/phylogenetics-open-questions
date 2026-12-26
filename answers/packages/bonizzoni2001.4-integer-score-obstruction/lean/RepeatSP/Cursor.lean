module
public import RepeatSP.Defs
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

variable {w u : Word} {n : ℕ}

lemma cursor (r : Row w n) {a b : ℕ} (lo : a ≤ b) (hi : b ≤ n) : r.p a ≤ r.p b := by
  induction b,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [r.step b hi]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

lemma cursorLT (r : Row w n) {a : ℕ} (hi : a < n) (ne : r.x a ≠ 0) : r.p a < w.len := by
  have h := cursor r (show a+1 ≤ n from hi) le_rfl
  rw [r.step a hi,ite_eq_right ne,r.last] at h
  exact h

lemma locate (r : Row w n) {z : ℕ} (h : z < w.len) :
    ∃ c, c < n ∧ r.p c = z ∧ r.x c ≠ 0 := by
  have aux (b : ℕ) (hb : b ≤ n) (h : z < r.p b) :
      ∃ c, c < b ∧ r.p c = z ∧ r.x c ≠ 0 := by
    induction b with
    | zero => rw [r.init] at h; omega
    | succ b ih =>
      by_cases e : z < r.p b
      · obtain ⟨c,l,y,p⟩ := ih (by omega) e
        exact ⟨c,by omega,y,p⟩
      rw [r.step b hb] at h
      split at h
      · omega
      next ne => exact ⟨b,by omega,by omega,ne⟩
  exact aux n le_rfl (by rw [r.last];exact h)

lemma cut (r : Row w n) {z : ℕ} (h : z ≤ w.len) :
    ∃ c, c ≤ n ∧ r.p c = z := by
  rcases h.eq_or_lt with eq|lt
  · exact ⟨n,le_rfl,r.last.trans eq.symm⟩
  obtain ⟨c,l,y,_⟩ := locate r lt
  exact ⟨c,l.le,y⟩

lemma before (r : Row w n) {a b : ℕ} (h : a ≤ n) (e : r.p a < r.p b) : a < b := by
  exact lt_of_not_ge (fun ge => e.not_ge (cursor r ge h))

lemma splitBill (f : ℕ → ℕ) {a b c : ℕ} (x : a ≤ b) (y : b ≤ c) :
    bill f a b + bill f b c = bill f a c :=
  sum_Ico_consecutive f x y

lemma subBill (f : ℕ → ℕ) {a b c d : ℕ} (x : a ≤ b) (y : c ≤ d) :
    bill f b c ≤ bill f a d :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico x y) (fun _ _ _ => Nat.zero_le _)

theorem drift {w u : Word} {n : ℕ} (r : Row w n) (s : Row u n) (f : ℕ → ℕ)
    (free : ∀ c, c < n → f c = 0 → r.x c = s.x c) (a b : ℕ) (lo : a ≤ b) (hi : b ≤ n) :
    r.p b + s.p a ≤ r.p a + s.p b + bill f a b := by
  induction b,lo using Nat.le_induction with
  | base => omega
  | succ b le ih =>
    have e := ih (by omega)
    rw [r.step b hi,s.step b hi]
    have next : bill f a (b+1) = bill f a b + f b := sum_Ico_succ_top le _
    by_cases z : f b = 0
    · rw [free b hi z]
      omega
    split_ifs <;> omega

theorem hit {w : Word} {n : ℕ} (r : Row w n) (f : ℕ → ℕ) (l b z q : ℕ)
    (start : r.p l ≤ z) (stop : z+q ≤ r.p b) (last : b ≤ n) (left : l ≤ n)
    (low : bill f l b < q) :
    ∃ c, l ≤ c ∧ c < b ∧ z ≤ r.p c ∧ r.p c < z+q ∧ r.x c ≠ 0 ∧ f c = 0 := by
  have top := (cursor r last le_rfl).trans r.last.le
  obtain ⟨a,ha,aeq,ane⟩ := locate r (show z < w.len by omega)
  have lower : l ≤ a := by
    by_contra! h
    have hx := cursor r (show a+1 ≤ l from h) left
    rw [r.step a ha,ite_eq_right ane] at hx
    omega
  obtain ⟨d,hd,deq⟩ := cut r (show z+q ≤ w.len by omega)
  let e := min d b
  have high : r.p e = z+q := by
    by_cases m : d ≤ b
    · simpa [e,min_eq_left m] using deq
    have u := cursor r (show b ≤ d by omega) hd
    rw [show e = b from min_eq_right (by omega)]
    omega
  have le : a ≤ e := (before r ha.le (b := e) (by omega)).le
  by_contra! h
  have compare : ∀ j, a ≤ j → j ≤ e → r.p j ≤ r.p a + bill f a j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => omega
    | succ j aj ih =>
      intro je
      have ue : e ≤ b := min_le_right _ _
      have jb : j < b := by omega
      have inc := ih (by omega)
      have next : bill f a (j+1) = bill f a j + f j := sum_Ico_succ_top aj _
      rw [r.step j (by omega)]
      split
      · omega
      next ne =>
        have p1 := cursor r aj (show j ≤ n by omega)
        have p2 := cursor r je (show e ≤ n by omega)
        rw [r.step j (by omega),ite_eq_right ne] at p2
        have pos := h j (by omega) jb (by omega) (by omega) ne
        omega
  have e1 := compare e le le_rfl
  have e2 := subBill f lower (show e ≤ b from min_le_right _ _)
  omega

end RepeatSP
