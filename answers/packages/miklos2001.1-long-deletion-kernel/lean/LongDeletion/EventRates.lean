module

public import LongDeletion.Defs

public section

open scoped BigOperators

namespace LongDeletion

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem wordsOfLength_length {w : List α} {n : ℕ} (h : w ∈ wordsOfLength α n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simpa [wordsOfLength] using congrArg List.length (Finset.mem_singleton.mp h)
  | succ n ih =>
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨word, hm, rfl⟩ := Finset.mem_image.mp ha
    simp [ih hm]

theorem state_length {K : ℕ} (x : State α K) : x.val.length ≤ K := by
  obtain ⟨m, hm, hx⟩ := Finset.mem_biUnion.mp x.property
  rw [wordsOfLength_length hx]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hm)

theorem total_deletion_nonneg (rates : Rates) : 0 ≤ rates.totalDeletion := by
  rw [← rates.deletion_hasSum.tsum_eq]
  exact tsum_nonneg fun n => rates.deletion_nonneg (n + 1)

theorem leave_rate_pos (rates : Rates) (n : ℕ) : 0 < leaveRate rates n := by
  unfold leaveRate
  have hd := total_deletion_nonneg rates
  have hb := rates.birth_pos
  positivity

theorem leave_rate_monotone (rates : Rates) {i j : ℕ} (h : i ≤ j) :
    leaveRate rates i ≤ leaveRate rates j := by
  unfold leaveRate
  have hp : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr <;> first | exact rates.birth_pos.le | exact total_deletion_nonneg rates

/-- The geometric batch rates sum to the original single-slot birth rate. -/
theorem geometric_birth_sum (rates : Rates) : HasSum (geometricBirth rates) rates.birth := by
  have hg := hasSum_geometric_of_lt_one
    (sub_nonneg.mpr rates.stop_lt_one.le)
    (show 1 - rates.stop < 1 by linarith [rates.stop_pos])
  have h := hg.mul_left (rates.birth * rates.stop)
  convert h using 1
  · rfl
  · rw [show 1 - (1 - rates.stop) = rates.stop by ring]
    field_simp [rates.stop_pos.ne']

private theorem birth_nonneg (rates : Rates) (j : ℕ) : 0 ≤ geometricBirth rates j := by
  unfold geometricBirth
  exact mul_nonneg (mul_nonneg rates.birth_pos.le rates.stop_pos.le)
    (pow_nonneg (sub_nonneg.mpr rates.stop_lt_one.le) _)

private theorem deletion_prefix_le (rates : Rates) (size : ℕ) :
    (∑ j ∈ Finset.range size, rates.deletion (j + 1)) ≤ rates.totalDeletion := by
  rw [← rates.deletion_hasSum.tsum_eq]
  exact rates.deletion_hasSum.summable.sum_le_tsum _ fun j _ => rates.deletion_nonneg (j + 1)

private theorem deletion_event_nonneg (rates : Rates) (terminal : Bool) (size extra : ℕ) :
    0 ≤ deletionEventRate rates terminal size extra := by
  unfold deletionEventRate
  split
  · exact sub_nonneg.mpr (deletion_prefix_le rates extra)
  · exact rates.deletion_nonneg (extra + 1)

/-- Terminal clipping aggregates the deletion tail at each nonempty suffix. -/
theorem terminal_deletion_sum (rates : Rates) (suffix : ℕ) (h : 0 < suffix) :
    (∑ j ∈ Finset.range suffix, deletionEventRate rates true suffix j) = rates.totalDeletion := by
  cases suffix with
  | zero => omega
  | succ d =>
    rw [Finset.sum_range_succ]
    have hprefix : (∑ j ∈ Finset.range d, deletionEventRate rates true (d + 1) j) =
        ∑ j ∈ Finset.range d, rates.deletion (j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn : j ≠ d := (Finset.mem_range.mp hj).ne
      simp [deletionEventRate, hn]
    rw [hprefix]
    simp [deletionEventRate]

private theorem deletion_event_prefix_le (rates : Rates) (terminal : Bool) (size : ℕ) :
    (∑ j ∈ Finset.range size, deletionEventRate rates terminal size j) ≤ rates.totalDeletion := by
  cases terminal with
  | false => simpa [deletionEventRate] using deletion_prefix_le rates size
  | true =>
    cases size with
    | zero => simpa using total_deletion_nonneg rates
    | succ d => rw [terminal_deletion_sum rates (d + 1) (Nat.succ_pos _)]

omit [Fintype α] in
theorem jump_rate_nonneg (rates : Rates) (terminal : Bool) (marker : α)
    (K : ℕ) (x y : List α) : 0 ≤ jumpRate rates terminal marker K x y := by
  unfold jumpRate
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split
    · exact birth_nonneg rates j
    · exact le_rfl
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split
    · exact deletion_event_nonneg rates terminal (x.length - i) j
    · exact le_rfl

private theorem destination_sum_le (K : ℕ) (word : List α) (value : ℝ) (hv : 0 ≤ value) :
    (∑ y : State α K, if word = y.val then value else 0) ≤ value := by
  classical
  by_cases hm : word ∈ wordsUpTo α K
  · let chosen : State α K := ⟨word, hm⟩
    have he (y : State α K) : word = y.val ↔ y = chosen := by
      exact ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩
    simp [he]
  · have hn (y : State α K) : word ≠ y.val := by
      intro he
      exact hm (he.symm ▸ y.property)
    simp [hn, hv]

theorem jump_row_le (rates : Rates) (terminal : Bool) (marker : α)
    (K : ℕ) (x : List α) :
    (∑ y : State α K, jumpRate rates terminal marker K x y.val) ≤ leaveRate rates x.length := by
  unfold jumpRate leaveRate
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.range (x.length + 1)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.range x.length)]
  apply add_le_add
  · calc
      _ ≤ ∑ i ∈ Finset.range (x.length + 1), rates.birth := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_comm]
        apply le_trans (Finset.sum_le_sum fun j _ =>
          destination_sum_le K (insertBlock marker x i (j + 1)) _ (birth_nonneg rates j))
        rw [← (geometric_birth_sum rates).tsum_eq]
        exact (geometric_birth_sum rates).summable.sum_le_tsum _ fun j _ => birth_nonneg rates j
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  · calc
      _ ≤ ∑ i ∈ Finset.range x.length, rates.totalDeletion := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_comm]
        apply le_trans (Finset.sum_le_sum fun j _ =>
          destination_sum_le K (deleteBlock x i (j + 1)) _
            (deletion_event_nonneg rates terminal (x.length - i) j))
        exact deletion_event_prefix_le rates terminal (x.length - i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]

end LongDeletion
