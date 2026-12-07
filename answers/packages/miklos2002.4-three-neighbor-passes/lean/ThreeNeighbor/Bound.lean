module

public import ThreeNeighbor.Defs

@[expose] public section

set_option autoImplicit false

open Finset

namespace ThreeNeighbor

theorem silent_transition_bound (rho : ℝ) (branch : Fin 3 → BranchTable) (piMax : ℝ)
    (hrho0 : 0 < rho) (_hrho1 : rho < 1) (hp0 : 0 ≤ piMax) (hp1 : piMax ≤ 1)
    (hs0 : ∀ i, 0 ≤ (branch i).survival) (hs1 : ∀ i, (branch i).survival < 1)
    (ha0 : ∀ i, 0 ≤ (branch i).extinct)
    (ha1 : ∀ i, (branch i).extinct ≤ 1 - (branch i).survival) :
    0 ≤ starAdvanceCenter rho branch silentState (fun _ => false) * piMax ∧
      starAdvanceCenter rho branch silentState (fun _ => false) * piMax ≤ rho := by
  have hstop0 (i : Fin 3) : 0 ≤ (branch i).stopAfterDeletion :=
    div_nonneg (ha0 i) (sub_nonneg.mpr (hs1 i).le)
  have hstop1 (i : Fin 3) : (branch i).stopAfterDeletion ≤ 1 := by
    unfold BranchTable.stopAfterDeletion
    exact (div_le_one (sub_pos.mpr (hs1 i))).mpr (ha1 i)
  have ha : ∀ i : Fin 3, 0 ≤ 1 - (branch i).survival := fun i => sub_nonneg.mpr (hs1 i).le
  have hA0 := prod_nonneg (s := (univ : Finset (Fin 3))) (fun i _ => hstop0 i)
  have hA1 := prod_le_one₀ (s := (univ : Finset (Fin 3))) (fun i _ => hstop0 i) (fun i _ => hstop1 i)
  have hB0 := prod_nonneg (s := (univ : Finset (Fin 3))) (fun i _ => ha i)
  have hB1 := prod_le_one₀ (s := (univ : Finset (Fin 3))) (fun i _ => ha i) (fun i _ => by linarith [hs0 i])
  simp only [starAdvanceCenter, starEndFamily, silentState, StarState.active, starBirth,
    Bool.false_eq_true, ite_false, eq_self, ite_true, sub_sub_cancel]
  exact ⟨by positivity, by
    calc
      _ ≤ ((1 * rho) * 1) * 1 := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hA1 hrho0.le) hB1 hB0 (by positivity)) hp1 hp0 (by positivity)
      _ = rho := by ring⟩

theorem one_silent_step (direct enter loop leave : ℝ)
    (he : 0 ≤ enter) (hl0 : 0 ≤ loop) (hl1 : loop < 1) (hr : 0 ≤ leave) :
    (∀ repeats, silentCandidate direct enter loop leave repeats ≤ max direct (enter * leave)) ∧
      (∃ repeats, silentCandidate direct enter loop leave repeats = max direct (enter * leave)) := by
  constructor
  · intro repeats
    cases repeats with
    | none => exact le_max_left _ _
    | some k =>
      apply le_trans _ (le_max_right _ _)
      simpa only [silentCandidate, mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ hl0 hl1.le) he) hr
  · by_cases h : direct ≤ enter * leave
    · exact ⟨some 0, by simp [silentCandidate, max_eq_right h]⟩
    · exact ⟨none, (max_eq_left (le_of_not_ge h)).symm⟩

theorem strict_block_gain (outside old next : ℝ) (ho : 0 < outside) (h : old < next) :
    outside * old < outside * next := by
  exact mul_lt_mul_of_pos_left h ho

theorem visited_state_bound {A : Type} (weight : A → ℝ) (initial : ℝ)
    (n : ℕ) (states : Fin n ↪ A)
    (hw : ∀ a, 0 ≤ weight a) (hs : Summable weight) (_hi : 0 < initial)
    (hvisited : ∀ i, initial ≤ weight (states i)) :
    (n : ℝ) * initial ≤ ∑' a, weight a := by
  calc
    (n : ℝ) * initial = ∑ _ : Fin n, initial := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : Fin n, weight (states i) := sum_le_sum (fun i _ => hvisited i)
    _ = ∑ a ∈ (univ : Finset (Fin n)).map states, weight a := (sum_map _ _ _).symm
    _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => hw _)

theorem visited_update_bound {A : Type} (weight : A → ℝ) (initial : ℝ)
    (updates : ℕ) (states : Fin (updates + 1) ↪ A)
    (hw : ∀ a, 0 ≤ weight a) (hs : Summable weight) (hi : 0 < initial)
    (hvisited : ∀ i, initial ≤ weight (states i)) :
    updates ≤ ⌊(∑' a, weight a) / initial⌋₊ - 1 := by
  have hstates : updates + 1 ≤ ⌊(∑' a, weight a) / initial⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hi).mpr (visited_state_bound weight initial _ states hw hs hi hvisited))
  omega

end ThreeNeighbor
