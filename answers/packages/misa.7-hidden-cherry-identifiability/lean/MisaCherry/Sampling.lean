import MisaCherry.Main
import MisaCherry.Chebyshev

namespace MisaCherry

/-- Paper Theorem 4: six distinct positive radial observations suffice for every
k >= 2. No distinctness condition on the six algebraic slopes is needed. -/
theorem six_reference_identifies {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (x : Fin 6 → ℝ) (hx : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hobs : ∀ i, response k u a b (x i) = response k v c d (x i)) :
    SameCherry u a b v c d := by
  let w : Fin 6 → ℝ := ![2 / denominator k (a * b), 2 / denominator k (a * b),
    -(2 / denominator k (a * b)), -(2 / denominator k (c * d)),
    -(2 / denominator k (c * d)), 2 / denominator k (c * d)]
  let slope : Fin 6 → ℝ := ![3 * u * a, 3 * u * b, 3 * u * (a * b),
    3 * v * c, 3 * v * d, 3 * v * (c * d)]
  have hslopes : ∀ i, 0 ≤ slope i := by
    intro i
    rcases h with ⟨hu, hu1, ha, ha1, hb, hb1⟩
    rcases h' with ⟨hv, hv1, hc, hc1, hd, hd1⟩
    fin_cases i
    · change 0 ≤ 3 * u * a
      positivity
    · change 0 ≤ 3 * u * b
      positivity
    · change 0 ≤ 3 * u * (a * b)
      positivity
    · change 0 ≤ 3 * v * c
      positivity
    · change 0 ≤ 3 * v * d
      positivity
    · change 0 ≤ 3 * v * (c * d)
      positivity
  have hdiff (z : ℝ) : Chebyshev.profile w slope k z =
      response k u a b z - response k v c d z := by
    simp [Chebyshev.profile, w, slope, Fin.sum_univ_succ, response]
    <;> ring
  have hzero : ∀ i, Chebyshev.profile w slope k (x i) = 0 := by
    intro i
    rw [hdiff, hobs i, sub_self]
  have hall := Chebyshev.sampled_zero 6 k w slope hslopes x hx hpos hzero
  apply profile_identifies hk h h'
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin (k + 1) => (i.val : ℝ) + 1)
  · intro i j hij
    apply Fin.ext
    exact_mod_cast add_right_cancel hij
  · intro i
    rw [profile_eval, profile_eval]
    have hh := hall ((i.val : ℝ) + 1) (by positivity)
    rw [hdiff] at hh
    exact sub_eq_zero.mp hh
  · simpa using Nat.lt_succ_of_le
      (max_le (profile_degree k u a b) (profile_degree k v c d))

/-- Paper Theorem 4: min(k+1,6) distinct positive observations identify a cherry. -/
theorem sampling_identifies {k n : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (hn : min (k + 1) 6 ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hobs : ∀ i, observation k u a b (x i) = observation k v c d (x i)) :
    SameCherry u a b v c d := by
  have hp : ∀ i, response k u a b (x i) = response k v c d (x i) := by
    intro i
    exact (observation_eq_iff (by omega) h h' (hpos i).le).mp (hobs i)
  have hor : k < n ∨ 6 ≤ n := by omega
  rcases hor with hkn | h6
  · apply profile_identifies hk h h'
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hx.injective
    · intro i
      simpa only [profile_eval] using hp i
    · simpa using lt_of_le_of_lt
        (max_le (profile_degree k u a b) (profile_degree k v c d)) hkn
  · let y : Fin 6 → ℝ := fun i => x ⟨i.val, lt_of_lt_of_le i.isLt h6⟩
    apply six_reference_identifies hk h h' y
    · intro i j hij
      exact hx (by simpa using hij)
    · intro i
      exact hpos _
    · intro i
      exact hp _

end MisaCherry
