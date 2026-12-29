module

public import GuideDuration.Bounds
public import GuideDuration.Paths

public section

namespace GuideDuration

open Finset

private lemma append_sum (h n : ℕ) (F : (Fin (h+(n+1)) → Choice) → ℚ) :
    (∑ path, F path) = ∑ path : Fin (h+n) → Choice, ∑ x : Choice,
      F (Fin.snoc (α := fun _ => Choice) path x) :=
  sum_extend (n := h+n) F

private lemma retain_snoc (h n : ℕ) (f : Law) (path : Fin (h+n) → Choice) (x : Choice) :
    retained h (n+1) (Fin.snoc (α := fun _ => Choice) path x) f = retained h n path f + f x := by
  unfold retained
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl ?_
    intro i _
    exact congrArg f (Fin.snoc_castSucc (α := fun _ => Choice) x path
      ⟨h+i.val, Nat.add_lt_add_left i.isLt h⟩)
  · exact congrArg f (Fin.snoc_last (α := fun _ => Choice) x path)

private lemma update_identity (p f : Law) (hp : IsLaw p) (zero : ∑ i, p i * f i = 0)
    (r s d : ℚ) (y : Choice) :
    ∑ x, kernel p r y x * (r * (s + f x)^2 + 2*(1-r)*(s + f x)*f x -
      (2-r)*(d + (f x)^2)) = r*s^2 + 2*(1-r)*s*f y - (2-r)*d := by
  calc
    _ = ∑ x, (kernel p r y x * (r*s^2 - (2-r)*d) +
        2*s*(kernel p r y x * f x)) := sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, kernel_sum p hp, ← mul_sum, kernel_apply, zero]
      ring

private lemma update_cross (p f : Law) (zero : ∑ i, p i * f i = 0)
    (r s : ℚ) (y : Choice) (kn : ∀ x, 0 ≤ kernel p r y x) :
    (1-r)*(s*f y) ≤ ∑ x, kernel p r y x * ((s + f x) * f x) := by
  calc
    _ = ∑ x, s * (kernel p r y x * f x) := by rw [← mul_sum, kernel_apply, zero]; ring
    _ ≤ _ := sum_le_sum fun x _ => by
      nlinarith only [mul_nonneg (kn x) (sq_nonneg (f x))]

private lemma moment_identity (p f : Law) (hp : IsLaw p) (zero : ∑ i, p i * f i = 0)
    (r : ℚ) (h n : ℕ) :
    ∑ path, historyWeight p r path * (r * (retained h n path f)^2 +
      2*(1-r)*retained h n path f*f (endpoint path) -
      (2-r)*retained h n path (fun i => (f i)^2)) = 0 := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [append_sum h n]
    have e (path : Fin (h+n) → Choice) (x : Choice) :
        endpoint (Fin.snoc (α := fun _ => Choice) path x) = x :=
      Fin.snoc_last (α := fun _ => Choice) x path
    simp only [extend_weight, retain_snoc, e, mul_assoc, ← mul_sum]
    refine Eq.trans ?_ ih
    refine sum_congr rfl (fun path _ => ?_)
    simpa only [mul_assoc] using congrArg (historyWeight p r path * ·)
      (update_identity p f hp zero r (retained h n path f)
        (retained h n path (fun i => (f i)^2)) (endpoint path))

private lemma moment_cross (p f : Law) (hp : IsLaw p) (zero : ∑ i, p i * f i = 0)
    (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1) (h n : ℕ) :
    0 ≤ ∑ path, historyWeight p r path * (retained h n path f * f (endpoint path)) := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [append_sum h n]
    have e (path : Fin (h+n) → Choice) (x : Choice) :
        endpoint (Fin.snoc (α := fun _ => Choice) path x) = x :=
      Fin.snoc_last (α := fun _ => Choice) x path
    simp only [extend_weight, retain_snoc, e, mul_assoc, ← mul_sum]
    refine le_trans (mul_nonneg (sub_nonneg.mpr hi) ih) ?_
    rw [mul_sum]
    apply sum_le_sum
    intro path _
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (history_nonneg p hp r lo hi path)
    apply update_cross p f zero
    intro i
    exact add_nonneg (ite_nonneg (sub_nonneg.mpr hi) le_rfl) (mul_nonneg lo (hp.1 i))

/-- For any centered statistic the retained second moment is controlled
by the sum of the individual second moments, including during transients. -/
theorem retained_second_moment (p f : Law) (hp : IsLaw p) (zero : ∑ i, p i * f i = 0)
    (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1) (h n : ℕ) :
    r * ∑ path, historyWeight p r path * (retained h n path f)^2 ≤
      (2-r) * ∑ path, historyWeight p r path * retained h n path (fun i => (f i)^2) := by
  have id := moment_identity p f hp zero r h n
  have nn := mul_nonneg (show 0 ≤ 2*(1-r) by linarith) (moment_cross p f hp zero r lo hi h n)
  refine le_of_add_le_of_nonneg_right ?_ nn
  apply sub_nonpos.mp
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact le_of_eq ((sum_congr rfl (fun _ _ => by ring)).trans id)

end GuideDuration
