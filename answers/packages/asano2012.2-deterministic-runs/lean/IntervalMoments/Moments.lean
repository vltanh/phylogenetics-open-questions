module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Polynomial

namespace IntervalMoments

structure Run where
  start : ℤ
  stop : ℤ
  nonempty : start < stop

def Inside (x : ℤ) (r : Run) : Prop := r.start ≤ x ∧ x < r.stop

def Covered (runs : List Run) (x : ℤ) : Prop := ∃ r ∈ runs, Inside x r

def Ordered (runs : List Run) : Prop := runs.Pairwise fun a b => a.stop ≤ b.start

noncomputable def factor (a : ℤ) : Polynomial ℤ := C 2 * X + C (1 - 2 * a)

noncomputable def runPolynomial (r : Run) : Polynomial ℤ := factor r.start * factor r.stop

noncomputable def separator : List Run → Polynomial ℤ
  | [] => 1
  | r :: rs => runPolynomial r * separator rs

theorem separator_degree (runs : List Run) : (separator runs).natDegree ≤ 2 * runs.length := by
  induction runs with
  | nil => simp [separator]
  | cons r rs ih =>
    have hRun : (runPolynomial r).natDegree ≤ 2 :=
      natDegree_mul_le_of_le natDegree_linear_le natDegree_linear_le
    simpa [separator, Nat.mul_succ, Nat.add_comm] using natDegree_mul_le_of_le hRun ih

private theorem covered_cons (r : Run) (rs : List Run) (x : ℤ) :
    Covered (r :: rs) x ↔ Inside x r ∨ Covered rs x := by
  simp only [Covered, List.mem_cons]
  aesop

private theorem run_negative {r : Run} {x : ℤ} (h : Inside x r) :
    (runPolynomial r).eval x < 0 := by
  obtain ⟨hLeft, hRight⟩ := h
  simp [runPolynomial, factor]
  exact mul_neg_of_pos_of_neg (by omega) (by omega)

private theorem run_positive {r : Run} {x : ℤ} (h : ¬ Inside x r) :
    0 < (runPolynomial r).eval x := by
  simp [runPolynomial, factor]
  have hOrdered := r.nonempty
  by_cases hx : x < r.start
  · exact mul_pos_of_neg_of_neg (by omega) (by omega)
  · have hr : r.stop ≤ x := by
      by_contra! e
      exact h ⟨by omega, e⟩
    exact mul_pos (by omega) (by omega)

theorem separator_sign (runs : List Run) (ordered : Ordered runs) (x : ℤ) :
    (Covered runs x → (separator runs).eval x < 0) ∧
      (¬ Covered runs x → 0 < (separator runs).eval x) := by
  induction runs with
  | nil => simp [Covered, separator]
  | cons r rs ih =>
    obtain ⟨precedes, later⟩ := List.pairwise_cons.mp ordered
    obtain ⟨negative, positive⟩ := ih later
    rw [covered_cons, separator, eval_mul]
    by_cases inside : Inside x r
    · have outsideTail : ¬ Covered rs x := by
        rintro ⟨t, ht, h⟩
        have hOrder := precedes t ht
        exact (not_lt_of_ge (hOrder.trans h.1)) inside.2
      exact ⟨fun _ => mul_neg_of_neg_of_pos (run_negative inside) (positive outsideTail),
        fun h => (h (Or.inl inside)).elim⟩
    · exact ⟨fun h => mul_neg_of_pos_of_neg (run_positive inside) (negative (h.resolve_left inside)),
        fun h => mul_pos (run_positive inside) (positive fun q => h (Or.inr q))⟩

def moment (A : Finset ℤ) (j : ℕ) : ℤ := ∑ x ∈ A, x ^ j

def signature (d : ℕ) (A : Finset ℤ) (j : Fin (d + 1)) : ℤ := moment A j

private theorem polynomial_sum_eq (p : Polynomial ℤ) (A B : Finset ℤ) (d : ℕ)
    (degree : p.natDegree ≤ d) (h : signature d A = signature d B) :
    (∑ x ∈ A, p.eval x) = ∑ x ∈ B, p.eval x := by
  have identity (U : Finset ℤ) :
      (∑ x ∈ U, p.eval x) = ∑ j ∈ Finset.range (d + 1), p.coeff j * moment U j := by
    simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le degree)]
    rw [Finset.sum_comm]
    simp_rw [moment, Finset.mul_sum]
  rw [identity A, identity B]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show moment A j = moment B j from congrFun h ⟨j, Finset.mem_range.mp hj⟩]

private theorem strict_sum_of_missing {A B : Finset ℤ} {f : ℤ → ℤ}
    (h₁ : ∀ x ∈ A \ B, f x < 0) (h₂ : ∀ x ∈ B \ A, 0 < f x) (different : A ≠ B) :
    (∑ x ∈ A, f x) < ∑ x ∈ B, f x := by
  have e₁ := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : A ∩ B ⊆ A)
  have e₂ := Finset.sum_sdiff (f := f) (Finset.inter_subset_right : A ∩ B ⊆ B)
  have d₁ : A \ (A ∩ B) = A \ B := by ext x; simp
  have d₂ : B \ (A ∩ B) = B \ A := by ext x; simp
  rw [d₁] at e₁
  rw [d₂] at e₂
  have hLeft : (∑ x ∈ A \ B, f x) ≤ 0 := Finset.sum_nonpos fun x hx => (h₁ x hx).le
  have hRight : 0 ≤ (∑ x ∈ B \ A, f x) := Finset.sum_nonneg fun x hx => (h₂ x hx).le
  by_cases left : A ⊆ B
  · have right : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr fun h => different (Finset.Subset.antisymm left h)
    obtain ⟨x, hx⟩ := right
    have hp : 0 < (∑ y ∈ B \ A, f y) := lt_of_lt_of_le (h₂ x hx)
      (Finset.single_le_sum (fun y hy => (h₂ y hy).le) hx)
    omega
  · obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr left
    have hn : (∑ y ∈ A \ B, f y) < 0 := by
      simpa using Finset.sum_lt_sum (fun y hy => (h₁ y hy).le) ⟨x, hx, h₁ x hx⟩
    omega

/-- The reference cluster comprises the integer points in disjoint runs.
The other cluster can be any finite set of integer ranks. -/
theorem signature_separates (runs : List Run) (ordered : Ordered runs)
    (A B : Finset ℤ) (represents : ∀ x, x ∈ A ↔ Covered runs x)
    (d : ℕ) (degree : 2 * runs.length ≤ d) :
    signature d A = signature d B ↔ A = B := by
  refine ⟨fun same => ?_, fun eq => by rw [eq]⟩
  by_contra different
  have eq := polynomial_sum_eq (separator runs) A B d
    ((separator_degree runs).trans degree) same
  have strict := strict_sum_of_missing
    (fun x hx => (separator_sign runs ordered x).1 ((represents x).mp (Finset.mem_sdiff.mp hx).1))
    (fun x hx => (separator_sign runs ordered x).2 (fun h => (Finset.mem_sdiff.mp hx).2 ((represents x).mpr h)))
    different
  exact (ne_of_lt strict) eq

theorem reference_bucket_exact (runs : List Run) (ordered : Ordered runs)
    (A : Finset ℤ) (represents : ∀ x, x ∈ A ↔ Covered runs x)
    (d : ℕ) (degree : 2 * runs.length ≤ d) (rows : List (Finset ℤ)) :
    rows.filter (fun B => decide (signature d A = signature d B)) =
      rows.filter (fun B => decide (A = B)) := by
  apply List.filter_congr
  intro B _
  have test := signature_separates runs ordered A B represents d degree
  by_cases h : A = B
  · simp [h]
  · have unequal : signature d A ≠ signature d B := fun e => h (test.mp e)
    simp [h, unequal]

def prefixSum (nativeRank : ℕ → ℤ) (j n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, nativeRank i ^ j

theorem prefix_interval (nativeRank : ℕ → ℤ) (j a b : ℕ) (ordered : a ≤ b) :
    prefixSum nativeRank j b - prefixSum nativeRank j a =
      ∑ i ∈ Finset.Ico a b, nativeRank i ^ j := by
  exact (Finset.sum_Ico_eq_sub _ ordered).symm

def countKey (d : ℕ) (key : Fin (d + 1) → ℤ) (rows : List (Finset ℤ)) : ℕ :=
  (rows.filter (fun B => decide (key = signature d B))).length

def countCluster (A : Finset ℤ) (rows : List (Finset ℤ)) : ℕ :=
  (rows.filter (fun B => decide (A = B))).length

theorem signature_intersection (A B : List (Finset ℤ)) (d : ℕ)
    (bounded : ∀ a ∈ A, ∃ runs : List Run, Ordered runs ∧ 2 * runs.length ≤ d ∧
      ∀ x, x ∈ a ↔ Covered runs x) :
    (∑ key ∈ A.toFinset.image (signature d), min (countKey d key A) (countKey d key B)) =
      ∑ a ∈ A.toFinset, min (countCluster a A) (countCluster a B) := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨runs, ordered, degree, represents⟩ := bounded a (List.mem_toFinset.mp ha)
    simp only [countKey, countCluster, reference_bucket_exact runs ordered a represents d degree]
  · intro a ha b _ equal
    obtain ⟨runs, ordered, degree, represents⟩ := bounded a (List.mem_toFinset.mp ha)
    exact (signature_separates runs ordered a b represents d degree).mp equal

end IntervalMoments
