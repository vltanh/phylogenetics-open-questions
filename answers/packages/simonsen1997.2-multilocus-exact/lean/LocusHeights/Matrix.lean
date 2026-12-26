module

public import LocusHeights.Polynomial

@[expose] public section

namespace LocusHeights

open scoped BigOperators

def Poly.allNonnegative (p : Poly) : Bool :=
  p.all fun t => 0 ≤ t.2.2

def Poly.positiveConstant (p : Poly) : Bool :=
  p.any fun t => t.1 == 0 && t.2.1 == 0 && 0 < t.2.2

private theorem of_nonnegative {p : Poly} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : p.allNonnegative) :
    ∀ x ∈ p.map (fun t => (t.2.2 : ℝ) * a ^ t.1 * b ^ t.2.1), 0 ≤ x := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have hC : (0 : ℝ) ≤ (t.2.2 : ℝ) := by
    exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp h t ht) : 0 ≤ t.2.2)
  exact mul_nonneg (mul_nonneg hC (pow_nonneg ha _)) (pow_nonneg hb _)

theorem eval_nonneg {p : Poly} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : p.allNonnegative) : 0 ≤ p.eval a b :=
  List.sum_nonneg (of_nonnegative ha hb h)

theorem eval_pos {p : Poly} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : p.allNonnegative) (hc : p.positiveConstant) : 0 < p.eval a b := by
  have hc' : (p.any fun t => t.1 == 0 && t.2.1 == 0 && 0 < t.2.2) = true := hc
  obtain ⟨t,ht,hc⟩ := List.any_eq_true.mp hc'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hC : (0 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast hc.2
  have hMem : (t.2.2 : ℝ) * a ^ t.1 * b ^ t.2.1 ∈
      p.map (fun t => (t.2.2 : ℝ) * a ^ t.1 * b ^ t.2.1) := List.mem_map_of_mem ht
  have hBound := List.single_le_sum (of_nonnegative ha hb h) _ hMem
  rw [hc.1.1,hc.1.2,pow_zero,pow_zero,mul_one,mul_one] at hBound
  exact hC.trans_le hBound

theorem eval_negated_term (p : Poly) (a b : ℝ) :
    Poly.eval (p.map fun t => (t.1,t.2.1,-t.2.2)) a b = -p.eval a b := by
  induction p with
  | nil => simp [Poly.eval]
  | cons h t ih =>
    simp only [List.map_cons,Poly.eval,List.sum_cons] at ih ⊢
    rw [ih,Int.cast_neg]
    ring

theorem eval_row_sum {n : ℕ} (row : Fin n → Poly) (a b : ℝ) :
    Poly.eval ((List.finRange n).flatMap row) a b = ∑ j, (row j).eval a b := by
  rw [← List.sum_ofFn]
  have h (s : List (Fin n)) :
      Poly.eval (s.flatMap row) a b = (s.map fun j => (row j).eval a b).sum := by
    induction s with
    | nil => simp [Poly.eval]
    | cons j s ih => simp [List.flatMap_cons,eval_append,ih]
  simpa [List.ofFn_eq_map] using h (List.finRange n)

/-- Positive row sums and nonpositive off-diagonal entries ensure a unique linear solve. -/
theorem positive_row_matrix_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hrow : ∀ i, 0 < ∑ j, A i j) : IsUnit A := by
  classical
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have hLin : Function.Injective (Matrix.toLin' A) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change A.mulVec v = 0 at hv
    by_contra bad
    have hExists : ∃ i : Fin n, v i ≠ 0 := by
      by_contra! e
      exact bad (funext e)
    obtain ⟨j,hj⟩ := hExists
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun j => |v j|) ⟨j,Finset.mem_univ j⟩
    have hAbs : ∀ j, |v j| ≤ |v i| := fun j => hi j (Finset.mem_univ j)
    have hPos : 0 < |v i| := (abs_pos.mpr hj).trans_le (hAbs j)
    have hZ : ∑ j, A i j * v j = 0 := congrFun hv i
    rcases le_or_gt 0 (v i) with h | h
    · have hAbove : (∑ j, A i j) * v i ≤ ∑ j, A i j * v j := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k _
        by_cases hik : i = k
        · subst k
          exact le_rfl
        · exact mul_le_mul_of_nonpos_left
            ((le_abs_self _).trans (by simpa only [abs_of_nonneg h] using hAbs k)) (hoff i k hik)
      have hp : 0 < v i := by rwa [abs_of_nonneg h] at hPos
      exact (not_lt_of_ge (hZ ▸ hAbove)) (mul_pos (hrow i) hp)
    · have hBelow : (∑ j, A i j * v j) ≤ (∑ j, A i j) * v i := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k _
        by_cases hik : i = k
        · subst k
          exact le_rfl
        · refine mul_le_mul_of_nonpos_left ?_ (hoff i k hik)
          have hneg : -v k ≤ -v i := (neg_le_abs _).trans
            (by simpa only [abs_of_neg h] using hAbs k)
          linarith
      exact (not_lt_of_ge (hZ ▸ hBelow)) (mul_neg_of_pos_of_neg (hrow i) h)
  exact hLin

end LocusHeights
