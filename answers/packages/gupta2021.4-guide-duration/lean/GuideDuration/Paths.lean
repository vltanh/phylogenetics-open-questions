module
public import GuideDuration.Defs

@[expose] public section

namespace GuideDuration

lemma history_nonneg (p : Law) (hp : IsLaw p) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    {n : ℕ} (path : Fin n → Choice) : 0 ≤ historyWeight p r path := by
  apply Finset.prod_nonneg
  intro i _
  unfold kernel
  exact add_nonneg (ite_nonneg (sub_nonneg.mpr hi) le_rfl)
    (mul_nonneg lo (hp.1 _))

private lemma kernel_sum (p : Law) (hp : IsLaw p) (r : ℚ) (i : Choice) :
    (∑ j, kernel p r i j) = 1 := by
  simp [kernel, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2]

private lemma kernel_apply (p f : Law) (r : ℚ) (i : Choice) :
    (∑ j, kernel p r i j * f j) = (1-r) * f i + r * ∑ j, p j * f j := by
  simp [kernel, add_mul, ite_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

private def endpoint : {n : ℕ} → (Fin n → Choice) → Choice
  | 0, _ => .worst
  | n+1, path => path (Fin.last n)

private lemma extend_weight (p : Law) (r : ℚ) {n : ℕ} (path : Fin n → Choice) (x : Choice) :
    historyWeight p r (Fin.snoc (α := fun _ => Choice) path x) =
      historyWeight p r path * kernel p r (endpoint path) x := by
  unfold historyWeight
  rw [Fin.prod_univ_castSucc, Fin.snoc_last]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro i _
    rw [Fin.snoc_castSucc]
    have h : i.val - 1 < n := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    have eq := Fin.snoc_castSucc (α := fun _ => Choice) x path ⟨i.val - 1, h⟩
    exact congrArg (fun z => kernel p r (if i.val = 0 then .worst else z) (path i)) eq
  · cases n with
    | zero => simp [endpoint]
    | succ n =>
      simp only [Fin.val_last, Nat.succ_ne_zero, ite_false, endpoint]
      exact congrArg (fun z => kernel p r z x)
        (Fin.snoc_castSucc (α := fun _ => Choice) x path (Fin.last n))

private lemma sum_extend {n : ℕ} (F : (Fin (n+1) → Choice) → ℚ) :
    (∑ path, F path) = ∑ path : Fin n → Choice, ∑ x : Choice,
      F (Fin.snoc (α := fun _ => Choice) path x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Choice)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

lemma history_sum (p : Law) (hp : IsLaw p) (r : ℚ) (n : ℕ) :
    (∑ path : Fin n → Choice, historyWeight p r path) = 1 := by
  induction n with
  | zero => simp [historyWeight]
  | succ n ih =>
    rw [sum_extend]
    simp only [extend_weight, ← Finset.mul_sum, kernel_sum p hp, mul_one, ih]

lemma history_marginal (p : Law) (hp : IsLaw p) (r : ℚ) (n : ℕ) (j : Fin n) (f : Law) :
    (∑ path : Fin n → Choice, historyWeight p r path * f (path j)) =
      (∑ i, p i * f i) + (1-r)^(j.val+1) * (f .worst - ∑ i, p i * f i) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [sum_extend]
    induction j using Fin.lastCases with
    | cast i =>
      simp only [extend_weight, Fin.snoc_castSucc, ← Finset.sum_mul,
        ← Finset.mul_sum, kernel_sum p hp, mul_one, Fin.val_castSucc]
      exact ih i
    | last =>
      have prev : (∑ path : Fin n → Choice, historyWeight p r path * f (endpoint path)) =
          (∑ i, p i * f i) + (1-r)^n * (f .worst - ∑ i, p i * f i) := by
        cases n with
        | zero => simp [endpoint, historyWeight]
        | succ n => exact ih (Fin.last n)
      simp only [extend_weight, Fin.snoc_last, mul_assoc, ← Finset.mul_sum, kernel_apply]
      simp only [mul_add, Finset.sum_add_distrib, Fin.val_last]
      have eq : (∑ path : Fin n → Choice, historyWeight p r path * ((1-r) * f (endpoint path))) =
          (1-r) * ∑ path : Fin n → Choice, historyWeight p r path * f (endpoint path) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      rw [eq, prev, ← Finset.sum_mul, history_sum p hp, pow_succ]
      ring

end GuideDuration
