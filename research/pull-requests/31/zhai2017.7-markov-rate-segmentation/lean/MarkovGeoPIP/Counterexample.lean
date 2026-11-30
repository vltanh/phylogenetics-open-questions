import MarkovGeoPIP.MaxProduct

namespace MarkovGeoPIP

theorem bridge_one_identity (p : ℝ) :
    exampleBridge p = 25 * Real.exp (-(52 / 100 : ℝ)) * exampleOne p := by
  have he : Real.exp (-(52 / 100 : ℝ)) =
      Real.exp (-(2 / 100 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  unfold exampleBridge exampleOne poissonBlock
  norm_num [Nat.factorial]
  rw [he]
  ring

theorem bridge_two_identity (p : ℝ) :
    exampleBridge p = (25 / 2) * Real.exp (-(1 / 2 : ℝ)) * exampleTwo p := by
  unfold exampleBridge exampleTwo poissonBlock
  norm_num [Nat.factorial]
  ring

theorem bridge_strict_improvement (p : ℝ) (hp : 0 < p) :
    exampleOne p < exampleBridge p ∧ exampleTwo p < exampleBridge p := by
  have h1 : 0 < exampleOne p := by unfold exampleOne poissonBlock; positivity
  have h2 : 0 < exampleTwo p := by unfold exampleTwo poissonBlock; positivity
  have he1 := Real.add_one_le_exp (-(52 / 100 : ℝ))
  have he2 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  constructor
  · rw [bridge_one_identity]
    have hratio : 1 < 25 * Real.exp (-(52 / 100 : ℝ)) := by linarith
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio h1
  · rw [bridge_two_identity]
    have hratio : 1 < (25 / 2) * Real.exp (-(1 / 2 : ℝ)) := by linarith
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio h2

theorem positive_history_of_total_two {C : Type*} (xs : List (C × ℕ))
    (hpos : ∀ x ∈ xs, 0 < x.2) (hsum : (xs.map Prod.snd).sum = 2) :
    (∃ a, xs = [(a, 2)]) ∨ (∃ a b, xs = [(a, 1), (b, 1)]) := by
  cases xs with
  | nil => simp at hsum
  | cons x tail =>
      rcases x with ⟨a, h⟩
      have hh : 0 < h := hpos (a, h) (by simp)
      cases tail with
      | nil =>
          have hh2 : h = 2 := by simpa using hsum
          exact Or.inl ⟨a, by simp [hh2]⟩
      | cons y rest =>
          rcases y with ⟨b, k⟩
          have hk : 0 < k := hpos (b, k) (by simp)
          cases rest with
          | nil =>
              have hh1 : h = 1 := by simp at hsum; omega
              have hk1 : k = 1 := by simp at hsum; omega
              exact Or.inr ⟨a, b, by simp [hh1, hk1]⟩
          | cons z rest =>
              have hz : 0 < z.2 := hpos z (by simp)
              simp only [List.map_cons, List.sum_cons, Prod.snd] at hsum
              omega

theorem noempty_history_bound (p : ℝ) (hp : 0 < p) (xs : List (Fin 3 × ℕ))
    (hpos : ∀ x ∈ xs, 0 < x.2) (hsum : (xs.map Prod.snd).sum = 2) :
    exampleRaw p xs ≤ max (exampleOne p) (exampleTwo p) := by
  have hzero : 0 ≤ max (exampleOne p) (exampleTwo p) := by
    have h : 0 ≤ exampleOne p := by unfold exampleOne poissonBlock; positivity
    exact h.trans (le_max_left _ _)
  rcases positive_history_of_total_two xs hpos hsum with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · by_cases ha : a = 0
    · subst a
      simpa [exampleRaw, rawWeight, exampleNu, exampleOne] using
        le_max_left (exampleOne p) (exampleTwo p)
    · simpa [exampleRaw, ha] using hzero
  · by_cases ha : a = 0
    · subst a
      by_cases hb : b = 1
      · subst b
        have heq : exampleRaw p [(0, 1), (1, 1)] = exampleTwo p := by
          simp [exampleRaw, rawWeight, exampleTransition, exampleNu, exampleTwo]
          ring
        rw [heq]
        exact le_max_right _ _
      · simpa [exampleRaw, rawWeight, exampleTransition, hb] using hzero
    · simpa [exampleRaw, ha] using hzero

theorem example_bridge_weight (p : ℝ) :
    exampleRaw p [(0, 1), (1, 0), (2, 1)] = exampleBridge p := by
  simp [exampleRaw, rawWeight, exampleTransition, exampleNu, exampleBridge]
  ring

theorem empty_bridge_beats_all_emptyfree (p : ℝ) (hp : 0 < p)
    (xs : List (Fin 3 × ℕ)) (hpos : ∀ x ∈ xs, 0 < x.2)
    (hsum : (xs.map Prod.snd).sum = 2) :
    exampleRaw p xs < exampleRaw p [(0, 1), (1, 0), (2, 1)] := by
  rw [example_bridge_weight]
  exact (noempty_history_bound p hp xs hpos hsum).trans_lt
    (max_lt (bridge_strict_improvement p hp).1 (bridge_strict_improvement p hp).2)

end MarkovGeoPIP
