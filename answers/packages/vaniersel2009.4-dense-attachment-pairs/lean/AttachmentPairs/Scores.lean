module
public import AttachmentPairs.Defs
public section

namespace AttachmentPairs

open scoped BigOperators

private theorem impulse_prefix (i a : Nat) :
    ∑ r ∈ Finset.range (i + 1), impulse a r = if a ≤ i then 1 else 0 := by
  simp [impulse]

theorem interval_prefix (lo hi i : Nat) (h : lo ≤ hi) :
    ∑ r ∈ Finset.range (i + 1), (impulse lo r - impulse hi r) = intervalIndicator lo hi i := by
  rw [Finset.sum_sub_distrib, impulse_prefix, impulse_prefix]
  by_cases hl : lo ≤ i
  · by_cases hh : hi ≤ i
    · simp [intervalIndicator, hl, hh, Nat.not_lt.mpr hh]
    · simp [intervalIndicator, hl, hh, Nat.lt_of_not_ge hh]
  · have hh : ¬ hi ≤ i := fun hb => hl (h.trans hb)
    simp [intervalIndicator, hl, hh]

theorem corners_four_updates (lo₁ hi₁ lo₂ hi₂ row col : Nat) (weight : ℤ) :
    corners lo₁ hi₁ lo₂ hi₂ weight row col =
      weight * impulse lo₁ row * impulse lo₂ col - weight * impulse lo₁ row * impulse hi₂ col -
      weight * impulse hi₁ row * impulse lo₂ col + weight * impulse hi₁ row * impulse hi₂ col := by
  unfold corners
  ring

theorem rectangle_prefix (lo₁ hi₁ lo₂ hi₂ i j : Nat) (weight : ℤ)
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) :
    prefixSum (corners lo₁ hi₁ lo₂ hi₂ weight) i j =
      weight * intervalIndicator lo₁ hi₁ i * intervalIndicator lo₂ hi₂ j := by
  simp only [prefixSum, corners, ← Finset.mul_sum, interval_prefix _ _ _ h₂]
  rw [← Finset.sum_mul, ← Finset.mul_sum, interval_prefix _ _ _ h₁]

theorem sum_rectangle_prefix {ι : Type} (indices : Finset ι) (rect : ι → Rectangle)
    (i j : Nat)
    (bounds : ∀ t ∈ indices, (rect t).firstLo ≤ (rect t).firstHi ∧
      (rect t).secondLo ≤ (rect t).secondHi) :
    prefixSum (fun r c => ∑ t ∈ indices, (rect t).corners r c) i j =
      ∑ t ∈ indices, (rect t).atPair i j := by
  unfold prefixSum
  simp_rw [Finset.sum_comm (t := indices)]
  refine Finset.sum_congr rfl fun t ht => ?_
  exact rectangle_prefix _ _ _ _ i j _ (bounds t ht).1 (bounds t ht).2

theorem runs_state_le (prev : Bool) (xs : List Bool) : runs prev xs ≤ runs false xs := by
  cases xs with
  | nil => simp [runs]
  | cons h t => cases prev <;> cases h <;> simp [runs]

theorem runs_append_bound (prev : Bool) (a b : List Bool) :
    runs prev (a ++ b) ≤ runs prev a + runs false b := by
  induction a generalizing prev with
  | nil => simpa [runs] using runs_state_le prev b
  | cons h t ih =>
    simp only [List.cons_append, runs, Nat.add_assoc]
    exact Nat.add_le_add_left (ih h) _

theorem component_runs (parts : List (List Bool))
    (bound : ∀ xs ∈ parts, runs false xs ≤ 1) :
    runs false parts.flatten ≤ parts.length := by
  induction parts with
  | nil => simp [runs]
  | cons a rest ih =>
    simp only [List.flatten_cons, List.length_cons]
    have ha := bound a (by simp)
    have hh := ih (fun xs hx => bound xs (by simp [hx]))
    have h := runs_append_bound false a rest.flatten
    omega

end AttachmentPairs
