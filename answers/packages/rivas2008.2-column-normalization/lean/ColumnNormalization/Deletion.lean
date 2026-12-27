module

public import ColumnNormalization.Erasure

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

theorem deletionPattern_bijective : Function.Bijective deletionPattern := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [deletionPattern]
  · intro u
    cases u with
    | none => exact ⟨(false, false), rfl⟩
    | some u => cases u with
      | leftOnly => exact ⟨(true, false), rfl⟩
      | rightOnly => exact ⟨(false, true), rfl⟩
      | both => exact ⟨(true, true), rfl⟩

/-- The column law is exactly the pushforward of two independent deletion coins. -/
theorem deletion_site_independent (d₁ d₂ : ℝ) (x : Bool × Bool) :
    deletionSite d₁ d₂ (deletionPattern x) =
      survivalWeight d₁ x.1 * survivalWeight d₂ x.2 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem deletion_site_nonneg (d₁ d₂ : ℝ)
    (h₁ : 0 ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ d₂ ∧ d₂ ≤ 1)
    (u : Option DeletionColumn) : 0 ≤ deletionSite d₁ d₂ u := by
  cases u with
  | none => exact mul_nonneg h₁.1 h₂.1
  | some u => cases u with
    | leftOnly => exact mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1
    | rightOnly => exact mul_nonneg h₁.1 (sub_nonneg.mpr h₂.2)
    | both => exact mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr h₂.2)

theorem deletion_site_normalized (d₁ d₂ : ℝ) : columnMass (deletionSite d₁ d₂) = 1 := by
  unfold columnMass
  rw [← deletionPattern_bijective.sum_comp (deletionSite d₁ d₂)]
  simp only [deletion_site_independent, Fintype.sum_prod_type, Fintype.sum_bool,
    survivalWeight]
  ring

/-- A geometric root length, with independent column outcomes at its ordered residues. -/
theorem deletion_history_weight (p d₁ d₂ : ℝ) (xs : List (Option DeletionColumn)) :
    wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u) xs =
      ((1 - p) * p ^ xs.length) * wordWeight (deletionSite d₁ d₂) xs := by
  rw [wordLaw, wordWeight_scale]
  ring

theorem deletion_history_normalized (p d₁ d₂ : ℝ)
    (hp : 0 ≤ p ∧ p < 1) (h₁ : 0 ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ d₂ ∧ d₂ ≤ 1) :
    HasSum (wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u)) 1 := by
  apply (word_law_normalized_iff _ (sub_pos.mpr hp.2) _
    (fun u => mul_nonneg hp.1 (deletion_site_nonneg d₁ d₂ h₁ h₂ u))).2
  have hm : columnMass (fun u => p * deletionSite d₁ d₂ u) = p := by
    rw [columnMass, ← Finset.mul_sum]
    change p * columnMass (deletionSite d₁ d₂) = p
    rw [deletion_site_normalized, mul_one]
  exact ⟨by simpa only [hm] using hp.2, by rw [hm]⟩

theorem deletion_half_weights :
    (fun u => (1 / 2 : ℝ) * deletionSite (1 / 2) (1 / 2) u) =
      augmentedWeight (1 / 8) (fun _ : DeletionColumn => 1 / 8) := by
  funext u
  cases u with
  | none => norm_num [deletionSite, augmentedWeight]
  | some u => cases u <;> norm_num [deletionSite, augmentedWeight]

/-- This is the probability of one *homologous* visible column. There is no choice of
interleaving or quotient convention in this event. -/
theorem deletion_single_homology_probability :
    erasedMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] = 4 / 49 := by
  rw [erased_mass_formula _ _ _ (by norm_num) (by norm_num)]
  norm_num [wordWeight]

theorem deletion_single_factor_probability :
    singleFactorMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] = 1 / 14 := by
  norm_num [singleFactorMass, wordWeight]

theorem deletion_marginal_disagrees :
    singleFactorMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] <
      erasedMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] := by
  rw [deletion_single_homology_probability, deletion_single_factor_probability]
  norm_num

/-- Already the distinct histories with at most three root residues outweigh equation (29).
The coefficient n is the number of possible ordered locations of the surviving root residue. -/
theorem deletion_finite_witness :
    (∑ n ∈ Finset.range 3, ((n + 1 : ℕ) : ℝ) * (1 / 2) * (1 / 8) ^ (n + 1)) =
      83 / 1024 ∧ (1 / 14 : ℝ) < 83 / 1024 := by
  norm_num [Finset.sum_range_succ]

theorem short_deletion_fibre (h : List (Option DeletionColumn)) (hh : h ∈ shortDeletionHistories) :
    eraseHidden h = [.both] := by
  simp only [shortDeletionHistories, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem short_deletion_mass :
    (∑ h ∈ shortDeletionHistories,
      wordLaw (1 / 2) (augmentedWeight (1 / 8) (fun _ : DeletionColumn => 1 / 8)) h) =
      83 / 1024 := by
  norm_num [shortDeletionHistories, wordLaw, wordWeight, augmentedWeight]

end ColumnNormalization
