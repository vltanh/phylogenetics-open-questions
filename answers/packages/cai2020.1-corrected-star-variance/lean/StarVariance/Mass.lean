module
public import StarVariance.Repeat

set_option maxHeartbeats 1200000
@[expose] public section
namespace StarVariance

lemma remainder_bound (l m : ℕ) (ε b : ℚ) (e : ε = 1 ∨ ε = -1) :
    (1/3:ℚ)^l * avg m (tail ε b m) ≤ avg (m+l) (tail ε b (m+l)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
      (remainder_step _ _ _ e)

lemma radial_event (m : ℕ) (t b ε : ℚ) (h : 2*m*t < b) :
    avg m (tail ε b m) ≤ prob m t := by
  apply avg_mono
  intro x hx
  have hx' : score m x ^ 2 ≤ 2*(3*(∑ i, (x i : ℚ)^2)-(m:ℚ)^2) := by
    rw [← hx]
    simp [score,Fin.sum_univ_succ]
    linarith only [sq_nonneg ((x 1:ℚ)-x 2)]
  unfold tail
  split
  · next ha =>
      unfold reject indicator pearsonRule
      simp only [decide_eq_true_eq]
      rw [ite_eq_left (by linarith only [hx',h,ha.2])]
  · unfold reject indicator
    split <;> norm_num

theorem positive_mass (m k : ℕ) (t : ℚ) (ht : 2 < t)
    (hk : 4*t ≤ k) (hm : k ≤ m) : (1/72:ℚ)^k ≤ prob m t := by
  have hk' : 0 < k := by exact_mod_cast (show (0:ℚ) < k by linarith)
  let n := m/k
  let l := m%k
  have hn : 1 ≤ n := Nat.div_pos hm hk'
  have hl : l < k := Nat.mod_lt m hk'
  have eq : k*n + l = m := Nat.div_add_mod m k
  have he : 2 * (m:ℚ)*t < (k:ℚ)^2*n := by
    have h1 : m < 2*(k*n) := by
      have : k ≤ k*n := Nat.le_mul_of_pos_right k hn
      omega
    have hm' : (m:ℚ) < 2*(k*n:ℚ) := by exact_mod_cast h1
    have h2 : 0 ≤ (k*n:ℚ) := by positivity
    linarith only [mul_lt_mul_of_pos_right hm' (show 0 < t by linarith),
      mul_le_mul_of_nonneg_right hk h2]
  obtain ⟨ε,hε,h⟩ := tail_mass n hn
  refine le_trans ?_ (radial_event m t _ ε he)
  let b := (k:ℚ)^2*n
  have hc := remainder_bound l (k*n) ε b hε
  rw [eq] at hc
  apply le_trans _ hc
  rw [show (1/72:ℚ) = (1/3)*(1/24) by norm_num,mul_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl.le)
    (independent_blocks n k ε hε h) (by positivity) (by positivity)

end StarVariance
