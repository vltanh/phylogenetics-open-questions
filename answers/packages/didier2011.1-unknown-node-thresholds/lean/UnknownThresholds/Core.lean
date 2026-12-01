import UnknownThresholds.Defs

namespace UnknownThresholds

theorem normalized_edge («λ» : ℝ) (hRatio : 0 < «λ») (s t : Bool) :
    (1 + «λ») * normalizedCost ((«λ» - 1) / («λ» + 1)) s t =
      2 * directedCost «λ» s t := by
  have hn : «λ» + 1 ≠ 0 := by linarith
  cases s <;> cases t <;>
    simp [normalizedCost, directedCost, change, bit] <;> field_simp [hn] <;> ring

theorem unknown_leaf («λ» : ℝ) (hRatio : 0 < «λ») (s t : Bool) :
    0 ≤ directedCost «λ» s t ∧ (directedCost «λ» s t = 0 ↔ s = t) := by
  cases s <;> cases t <;> simp [directedCost, hRatio.ne', le_of_lt hRatio]

theorem boundary_expansion (θ : ℝ) (s t : Bool) :
    change s t = bit t + (1 - 2 * bit t) * bit s := by
  cases s <;> cases t <;> norm_num [change, bit]

theorem unary_parent_boundary (θ : ℝ) (s t : Bool) :
    normalizedCost θ s t = bit s + θ * bit s +
      ((1 - 2 * bit s) - θ) * bit t := by
  cases s <;> cases t <;> simp [normalizedCost, change, bit] <;> ring

theorem unary_child_boundary (θ : ℝ) (s t : Bool) :
    normalizedCost θ s t = bit t - θ * bit t +
      ((1 - 2 * bit t) + θ) * bit s := by
  cases s <;> cases t <;> simp [normalizedCost, change, bit] <;> ring

theorem clamp_min_identity (a b : ℝ) :
    min (a + 1) b - min a (b + 1) = clamp (b - a) := by
  unfold clamp
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem clamp_monotone : Monotone clamp := by
  intro x y hxy
  exact max_le_max le_rfl (min_le_min le_rfl hxy)

theorem clamp_continuous : Continuous clamp := by
  exact continuous_const.max (continuous_const.min continuous_id)

theorem dp_lower (t : CoreTree) (θ : ℝ) (x : Labels t) :
    dp t θ (rootLabel t x) ≤ energy t x θ := by
  induction t with
  | node a b n children ih =>
    rcases x with ⟨s, xs⟩
    simp only [dp, rootLabel, energy]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i hi
    have hc := ih i (xs i)
    change _ ≤ energy (children i) (xs i) θ + change s (rootLabel (children i) (xs i))
    cases h : rootLabel (children i) (xs i)
    · exact (min_le_left _ _).trans (add_le_add_left (by simpa [h] using hc) _)
    · exact (min_le_right _ _).trans (add_le_add_left (by simpa [h] using hc) _)

theorem dp_attained (t : CoreTree) (θ : ℝ) (s : Bool) :
    ∃ x : Labels t, rootLabel t x = s ∧ energy t x θ = dp t θ s := by
  classical
  induction t generalizing s with
  | node a b n children ih =>
    let state : Fin n → Bool := fun i =>
      if dp (children i) θ false + change s false ≤
        dp (children i) θ true + change s true then false else true
    have hs : ∀ i : Fin n, ∃ x : Labels (children i),
        rootLabel (children i) x = state i ∧ energy (children i) x θ =
          dp (children i) θ (state i) := fun i => ih i (state i)
    choose xs hx hxval using hs
    refine ⟨(s, xs), rfl, ?_⟩
    simp only [energy, dp]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hx i, hxval i]
    dsimp [state]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm

theorem message_difference (t : CoreTree) (θ : ℝ) :
    dp t θ true - dp t θ false = message t θ := by
  induction t with
  | node a b n children ih =>
    simp only [dp, bit, Bool.false_eq_true, if_false, if_true, one_mul, zero_mul,
      change, Bool.true_eq_false, Bool.false_eq_true, message]
    have hsum : (∑ i : Fin n, min (dp (children i) θ false + 1) (dp (children i) θ true)) -
        (∑ i : Fin n, min (dp (children i) θ false) (dp (children i) θ true + 1)) =
        ∑ i : Fin n, clamp (message (children i) θ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [clamp_min_identity, ih i]
    simpa only [add_zero, zero_add, add_sub_assoc] using
      congrArg (fun z : ℝ => a + b * θ + z) hsum

theorem possible_iff_dp (t : CoreTree) (θ : ℝ) (s : Bool) :
    Possible t θ s ↔ dp t θ s ≤ dp t θ (!s) := by
  constructor
  · rintro ⟨x, hx, hopt⟩
    obtain ⟨y, hy, hyv⟩ := dp_attained t θ (!s)
    have hlo := dp_lower t θ x
    rw [hx] at hlo
    exact hlo.trans (by simpa [hyv] using hopt y)
  · intro h
    obtain ⟨x, hx, hxv⟩ := dp_attained t θ s
    refine ⟨x, hx, ?_⟩
    intro y
    rw [hxv]
    have hlo := dp_lower t θ y
    by_cases hs : rootLabel t y = s
    · simpa [hs] using hlo
    · have heq : rootLabel t y = !s := by
        cases s <;> cases hy : rootLabel t y <;> simp_all
      exact h.trans (by simpa [heq] using hlo)

theorem possible_one_iff (t : CoreTree) (θ : ℝ) :
    Possible t θ true ↔ message t θ ≤ 0 := by
  rw [possible_iff_dp]
  simp only [Bool.not_true]
  rw [← message_difference]
  exact (sub_nonpos).symm

theorem possible_zero_iff (t : CoreTree) (θ : ℝ) :
    Possible t θ false ↔ 0 ≤ message t θ := by
  rw [possible_iff_dp]
  simp only [Bool.not_false]
  rw [← message_difference]
  exact (sub_nonneg).symm

theorem message_monotone (t : CoreTree) (ht : Nonnegative t) : Monotone (message t) := by
  induction t with
  | node a b n children ih =>
    rcases ht with ⟨hb, hc⟩
    intro x y hxy
    simp only [message]
    apply add_le_add
    · nlinarith
    · apply Finset.sum_le_sum
      intro i hi
      exact clamp_monotone (ih i (hc i) hxy)

theorem message_continuous (t : CoreTree) : Continuous (message t) := by
  induction t with
  | node a b n children ih =>
    change Continuous (fun θ : ℝ => a + b * θ +
      ∑ i : Fin n, clamp (message (children i) θ))
    exact (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_finsetSum Finset.univ (fun i _ => clamp_continuous.comp (ih i)))

theorem state_availability_monotone (t : CoreTree) (ht : Nonnegative t)
    (θ φ : ℝ) (hθφ : θ ≤ φ) :
    (Possible t φ true → Possible t θ true) ∧
      (Possible t θ false → Possible t φ false) := by
  constructor
  · rw [possible_one_iff, possible_one_iff]
    exact fun h => (message_monotone t ht hθφ).trans h
  · rw [possible_zero_iff, possible_zero_iff]
    exact fun h => h.trans (message_monotone t ht hθφ)

end UnknownThresholds
