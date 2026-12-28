module
public import StarVariance.Blocks

set_option maxHeartbeats 1600000
@[expose] public section
namespace StarVariance

lemma concat (n m : ℕ) (f : Reward) :
    avg (n+m) f = avg n (fun x => avg m (fun y => f (x+y))) := by
  have h (a : Counts) : singleWalk uniform f m a = avg m (fun y => f (a+y)) := by
    suffices ∀ y, singleWalk uniform f m (a+y) =
        singleWalk uniform (fun z => f (a+z)) m y by
      simpa [avg,show zeroCounts = (0:Counts) by rfl] using this zeroCounts
    induction m with
    | zero => intro; rfl
    | succ m ih =>
      intro y
      rw [singleWalk,singleWalk]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : inc (a+y) i = a+inc y i := by
        funext j
        simp [inc,add_assoc]
        split <;> rfl
      rw [he,ih]
  suffices ∀ a, singleWalk uniform f (n+m) a =
      singleWalk uniform (fun x => avg m (fun y => f (x+y))) n a from this _
  induction n with
  | zero => intro a; rw [zero_add]; exact h _
  | succ n ih =>
    intro a
    rw [Nat.succ_add,singleWalk,singleWalk]
    simp_rw [ih]

lemma accumulate {u v a k : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (h : k^2 * a ≤ u^2) (g : a ≤ v^2) : (k+1)^2 * a ≤ (u+v)^2 := by
  have h₁ : (k*a)^2 ≤ (u*v)^2 := by
    rw [mul_pow,mul_pow,sq a,← mul_assoc]
    exact mul_le_mul h g ha (sq_nonneg _)
  have h₂ : k*a ≤ u*v := le_of_sq_le_sq h₁ (mul_nonneg hu hv)
  linarith

theorem independent_blocks (n k : ℕ) (ε : ℚ) (e : ε = 1 ∨ ε = -1)
    (h : 1/24 ≤ avg n (tail ε n n)) :
    (1/24:ℚ)^k ≤ avg (k*n) (tail ε ((k:ℚ)^2*n) (k*n)) := by
  induction k with
  | zero => simp [avg,singleWalk,tail,score,zeroCounts]
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ,concat]
    apply le_trans (mul_le_mul ih h (by norm_num) ((pow_nonneg (by norm_num) _).trans ih))
    rw [mul_comm,← avg_mul]
    refine avg_mono _ fun x _ => ?_
    rw [mul_comm,← avg_mul]
    refine avg_mono _ fun y _ => ?_
    by_cases hx : 0 ≤ ε * score (k*n) x ∧ (k:ℚ)^2*n ≤ score (k*n) x ^ 2
    · by_cases hy : 0 ≤ ε * score n y ∧ (n:ℚ) ≤ score n y ^ 2
      · have he : score (k*n+n) (x+y) = score (k*n) x + score n y := by
          simp [score]
          ring
        have he' (z : ℚ) : (ε*z)^2 = z^2 := by rcases e with rfl|rfl <;> ring
        have ht := accumulate hx.1 hy.1 (a := n) (k := k) (by positivity)
          (by rw [he'];exact hx.2) (by rw [he'];exact hy.2)
        rw [← mul_add,he'] at ht
        unfold tail
        rw [ite_eq_left hx,ite_eq_left hy,ite_eq_left ⟨by rw [he,mul_add];exact add_nonneg hx.1 hy.1,
          by rw [he];push_cast;exact ht⟩]
        simp
      · simp only [tail,ite_eq_right hy,mul_zero]
        split <;> norm_num
    · simp only [tail,ite_eq_right hx,zero_mul]
      split <;> norm_num

lemma remainder_step (m : ℕ) (ε b : ℚ) (e : ε = 1 ∨ ε = -1) :
    1/3 * avg m (tail ε b m) ≤ avg (m+1) (tail ε b (m+1)) := by
  rw [← avg_mul,avg_step]
  apply avg_mono
  intro x _
  unfold smooth
  have t₀ := tail_nn ε b (m+1) (inc x 0)
  have t₁ := tail_nn ε b (m+1) (inc x 1)
  have t₂ := tail_nn ε b (m+1) (inc x 2)
  by_cases hx : 0 ≤ ε * score m x ∧ b ≤ score m x ^ 2
  · rw [show tail ε b m x = 1 from ite_eq_left hx]
    rcases e with rfl|rfl
    · have ht : score (m+1) (inc x 0) = score m x + 2 := by simp [score,inc];ring
      have : tail 1 b (m+1) (inc x 0) = 1 := by
        unfold tail
        rw [ht]
        apply ite_eq_left
        constructor <;> nlinarith [hx.1,hx.2]
      linarith
    · have ht : score (m+1) (inc x 1) = score m x - 1 := by simp [score,inc];ring
      have : tail (-1) b (m+1) (inc x 1) = 1 := by
        unfold tail
        rw [ht]
        apply ite_eq_left
        constructor <;> nlinarith [hx.1,hx.2]
      linarith
  · rw [show tail ε b m x = 0 from ite_eq_right hx]
    linarith

end StarVariance
