import TrivialAlignment.OptimizationDefs
import TrivialAlignment.Partition
import TrivialAlignment.Alignment

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

theorem zeroLikelihood_le_expand {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (A : Alignment n α) : zeroLikelihood π A ≤ wordWeight π (expand A) := by
  induction A with
  | nil => simp [zeroLikelihood, expand, wordWeight]
  | cons c A ih =>
      change zeroMass π c * zeroLikelihood π A ≤
        wordWeight π (columnLetters c ++ expand A)
      rw [wordWeight_append, wordWeight_columnLetters]
      exact mul_le_mul (zeroMass_le_columnBound π hπ hsum c) ih
        (by
          unfold zeroLikelihood
          exact List.prod_nonneg (by
            intro x hx
            obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
            exact zeroMass_nonneg π hπ d))
        (columnBound_nonneg π hπ c)

theorem forestLikelihoodFrom_nonneg {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (component : ℕ → H → Fin (n + 1) → κ) (start : ℕ) (A : Alignment n α) :
    0 ≤ forestLikelihoodFrom π weight component start A := by
  induction A generalizing start with
  | nil => simp [forestLikelihoodFrom]
  | cons c A ih =>
      exact mul_nonneg (forestMixture_nonneg π hπ (weight start) (hw start)
        (component start) c) (ih (start + 1))

theorem forestLikelihoodFrom_le_expand {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ) (start : ℕ)
    (A : Alignment n α) :
    forestLikelihoodFrom π weight component start A ≤ wordWeight π (expand A) := by
  induction A generalizing start with
  | nil => simp [forestLikelihoodFrom, expand, wordWeight]
  | cons c A ih =>
      change forestMixture π (weight start) (component start) c *
          forestLikelihoodFrom π weight component (start + 1) A ≤
        wordWeight π (columnLetters c ++ expand A)
      rw [wordWeight_append, wordWeight_columnLetters]
      exact mul_le_mul
        (forestMixture_le_columnBound π hπ hsum (weight start) (hw start)
          (hweight start) (component start) c)
        (ih (start + 1))
        (forestLikelihoodFrom_nonneg π hπ weight hw component (start + 1) A)
        (columnBound_nonneg π hπ c)

theorem forestLikelihood_le_expand {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) :
    forestLikelihood π weight component A ≤ wordWeight π (expand A) := by
  exact forestLikelihoodFrom_le_expand π hπ hsum weight hw hweight component 0 A

/-- Every unrestricted alignment is dominated by a concrete zero-edge alignment
of the same input strings. No likelihood inequality is assumed. -/
theorem dominating_zero_alignment {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ c h, 0 ≤ weight c h)
    (hweight : ∀ c, ∑ h, weight c h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) :
    ∃ B : Alignment n α, Realizes B input ∧
      forestLikelihood π weight component A ≤ zeroLikelihood π B := by
  obtain ⟨B, hB, hbound⟩ := exists_alignment_of_common π hπ input (expand A)
    (expand_realizes_common A input hA)
  exact ⟨B, hB, (forestLikelihood_le_expand π hπ hsum weight hw hweight component A).trans hbound⟩

/-- Exact threshold feasibility, using the actual zero-edge probability law. -/
theorem zero_feasibility_iff {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (input : Fin (n + 1) → List α) (threshold : ℝ) :
    (∃ A : Alignment n α, Realizes A input ∧ threshold ≤ zeroLikelihood π A) ↔
      ∃ w : List α, Common input w ∧ threshold ≤ wordWeight π w := by
  constructor
  · rintro ⟨A, hA, hb⟩
    exact ⟨expand A, expand_realizes_common A input hA,
      hb.trans (zeroLikelihood_le_expand π hπ hsum A)⟩
  · rintro ⟨w, hw, hb⟩
    obtain ⟨A, hA, ha⟩ := exists_alignment_of_common π hπ input w hw
    exact ⟨A, hA, hb.trans ha⟩

theorem optimal_common_witness {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (input : Fin (n + 1) → List α) (w : List α) (hbest : BestCommon π input w) :
    ∃ A : Alignment n α, Realizes A input ∧ zeroLikelihood π A = wordWeight π w := by
  obtain ⟨A, hA, hlo⟩ := exists_alignment_of_common π hπ input w hbest.1
  refine ⟨A, hA, le_antisymm ?_ hlo⟩
  exact (zeroLikelihood_le_expand π hπ hsum A).trans
    (hbest.2 _ (expand_realizes_common A input hA))

/-- Joint composition fitting preserves the exact feasible-value profile over
any common allowed set of probability vectors, without compactness assumptions. -/
theorem estimated_composition_feasibility {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (Allowed : (α → ℝ) → Prop)
    (hprob : ∀ π, Allowed π → (∀ a, 0 ≤ π a) ∧ (∑ a, π a = 1))
    (input : Fin (n + 1) → List α) (threshold : ℝ) :
    (∃ π, Allowed π ∧ ∃ A : Alignment n α,
      Realizes A input ∧ threshold ≤ zeroLikelihood π A) ↔
    (∃ π, Allowed π ∧ ∃ w : List α,
      Common input w ∧ threshold ≤ wordWeight π w) := by
  constructor
  · rintro ⟨π, hπ, hA⟩
    exact ⟨π, hπ, (zero_feasibility_iff π (hprob π hπ).1 (hprob π hπ).2 input threshold).mp hA⟩
  · rintro ⟨π, hπ, hw⟩
    exact ⟨π, hπ, (zero_feasibility_iff π (hprob π hπ).1 (hprob π hπ).2 input threshold).mpr hw⟩

theorem optimal_common_upper {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ c h, 0 ≤ weight c h)
    (hweight : ∀ c, ∑ h, weight c h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A ≤ wordWeight π w := by
  exact (forestLikelihood_le_expand π hπ hsum weight hw hweight component A).trans
    (hbest.2 _ (expand_realizes_common A input hA))

theorem uniform_wordWeight {α : Type*} (ρ : ℝ) (w : List α) :
    wordWeight (fun _ : α => ρ) w = ρ ^ w.length := by
  induction w with
  | nil => simp [wordWeight]
  | cons a w ih => simpa [wordWeight, pow_succ, mul_comm] using congrArg (fun x : ℝ => ρ*x) ih

theorem decreasing_pow {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {m k : ℕ} (hmk : m < k) : ρ ^ k < ρ ^ m := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
      have hstep : ρ ^ (k + 1) < ρ ^ k := by
        rw [pow_succ]
        simpa using mul_lt_mul_of_pos_left hρ1 (pow_pos hρ k)
      by_cases heq : m = k
      · simpa [heq] using hstep
      · exact hstep.trans (ih (by omega))

theorem uniform_threshold {α : Type*} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (w : List α) (k : ℕ) :
    ρ ^ k ≤ wordWeight (fun _ : α => ρ) w ↔ w.length ≤ k := by
  rw [uniform_wordWeight]
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (decreasing_pow hρ hρ1 (by omega))
  · intro h
    by_cases heq : w.length = k
    · rw [heq]
    · exact le_of_lt (decreasing_pow hρ hρ1 (by omega))

/-- The exact decision-problem reduction. Binary SCS hardness itself is cited,
not reproved or assumed as an additional axiom. -/
theorem uniform_feasibility_iff {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hsum : ∑ _a : α, ρ = 1)
    (input : Fin (n + 1) → List α) (k : ℕ) :
    (∃ A : Alignment n α, Realizes A input ∧ ρ ^ k ≤ zeroLikelihood (fun _ : α => ρ) A) ↔
      ∃ w : List α, Common input w ∧ w.length ≤ k := by
  rw [zero_feasibility_iff (fun _ : α => ρ) (fun _ => le_of_lt hρ) hsum]
  simp_rw [uniform_threshold hρ hρ1]

theorem k80_counterexample :
    k80Transition (1 / 2) (1 / 8) = 5 / 16 ∧
    (1 / 4 : ℝ) * k80Transition (1 / 2) (1 / 8) = 5 / 64 ∧
    (1 / 4 : ℝ) ^ 2 < (1 / 4) * k80Transition (1 / 2) (1 / 8) := by
  norm_num [k80Transition]

end TrivialAlignment
