module
public import SiteConsistency.DPContext
public noncomputable section
namespace SiteConsistency

/-- Formal part of `rec`: optimal value recurrence. -/
theorem value_rec (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b) :
    optimum B w a b = whole B w a b + bestChild B w a b := by
  exact DP.value B w ok pos a b hab

/-- Formal part of `rec`: fuel evaluation of the recurrence. -/
theorem table_correct (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (fuel a b : ℕ) (depth : b+1-a ≤ fuel) :
    table B w fuel a b = optimum B w a b := by
  classical
  have empty : ∀ x y, y < x → optimum B w x y = 0 := by
    intro x y hy
    have no : available B x y = ∅ := by
      ext e
      simp only [available, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨he,hx,hz⟩
      have hv := ok e he
      unfold valid at hv
      omega
    simp [optimum, feasible, no, laminar, score]
  induction fuel generalizing a b with
  | zero =>
    have h : b < a := by omega
    simp [table, empty _ _ h]
  | succ n ih =>
    by_cases h : b < a
    · simp [table, h, empty _ _ h]
    · have ha : a ≤ b := by omega
      rw [value_rec B w ok pos a b ha]
      simp only [table, ite_eq_right h, bestChild]
      rw [ih (a+1) b (by omega)]
      congr 2
      apply Finset.sup_congr rfl
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hkb := Finset.mem_range.mp hk'.1
      have hak := ok (a,k) hk'.2
      unfold valid at hak
      rw [ih a k (by omega), ih (k+1) b (by omega)]

/-- Formal part of `count`: distinct optimal retention sets. -/
theorem count_rec (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b) :
    let d := optimum B w
    let c := countSets B w
    let v := bestChild B w a b
    c a b = (if d (a+1) b = v then c (a+1) b else 0) +
      (ends B a b).sum (fun k => if d a k + d (k+1) b = v
        then c a k * c (k+1) b else 0) := by
  exact DP.count B w ok pos a b hab

/-- Formal part of `count`: marked-state context times inside count. -/
theorem marginal (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b)
    (e : Span) (mem : e ∈ available B a b) :
    ((bestSets B w a b).filter fun H => e ∈ H).card =
      contexts B w e (b-a+1) a b * countSets B w e.1 e.2 := by
  exact DP.marginal B w ok pos a b hab e mem

/-- Formal part of `rec`: dense-matrix table-size arithmetic. -/
theorem table_bound (n m t : ℕ) (hn : t ≤ n) (hm : t ≤ 2*m) :
    t*t + t*m ≤ 3*(n*m) := by
  calc
    t*t + t*m ≤ n*(2*m) + n*m := Nat.add_le_add (Nat.mul_le_mul hn hm)
      (Nat.mul_le_mul_right m hn)
    _ = 3*(n*m) := by ring

end SiteConsistency
