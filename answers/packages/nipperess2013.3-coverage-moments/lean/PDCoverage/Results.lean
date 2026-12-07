module

public import PDCoverage.Defs
import Mathlib.Tactic

public section

open Finset BigOperators

namespace PDCoverage

variable {Mark Edge : Type*} [DecidableEq Mark]

theorem avoid_probability (population banned : Finset Mark) (depth : ℕ) :
    average population depth (fun s => avoids s banned) =
      avoidProbability population depth banned := by
  classical
  have eqFilter : ((population.powersetCard depth).filter (fun s => Disjoint s banned)) =
      (population \ banned).powersetCard depth := by
    ext sample
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, hc⟩, hd⟩
      refine ⟨?_, hc⟩
      intro mark hm
      exact mem_sdiff.mpr ⟨hs hm, fun hb => disjoint_left.mp hd hm hb⟩
    · rintro ⟨hs, hc⟩
      refine ⟨⟨fun mark hm => (mem_sdiff.mp (hs hm)).1, hc⟩, disjoint_left.mpr ?_⟩
      exact fun _ hm hb => (mem_sdiff.mp (hs hm)).2 hb
  simp only [average, avoids, avoidProbability]
  rw [← sum_filter, eqFilter]
  simp

theorem signed_hit_probability (population banned : Finset Mark) (depth : ℕ)
    (required : List (Finset Mark)) :
    average population depth (fun s => avoids s banned * hits s required) =
      signedAvoid population depth banned required := by
  induction required generalizing banned with
  | nil => simpa [signedAvoid, hits] using avoid_probability population banned depth
  | cons group rest ih =>
      have pointwise (s : Finset Mark) :
          avoids s banned * hits s (group :: rest) =
            avoids s banned * hits s rest - avoids s (banned ∪ group) * hits s rest := by
        by_cases hb : Disjoint s banned <;> by_cases hg : Disjoint s group <;>
          simp [avoids, hits, hb, hg]
      simp only [signedAvoid, ← ih, average]
      simp_rw [pointwise]
      rw [sum_sub_distrib, sub_div]

theorem hit_probability (population : Finset Mark) (depth : ℕ)
    (required : List (Finset Mark)) :
    average population depth (fun s => hits s required) =
      hitProbability population depth required := by
  simpa [avoids, hitProbability] using
    signed_hit_probability population ∅ depth required

theorem hits_append (s : Finset Mark) (a b : List (Finset Mark)) :
    hits s (a ++ b) = hits s a * hits s b := by
  unfold hits
  rw [List.all_append]
  cases a.all (fun group => !decide (Disjoint s group)) <;>
    cases b.all (fun group => !decide (Disjoint s group)) <;> norm_num

theorem pd_mean (population : Finset Mark) (depth : ℕ) (edges : Finset Edge)
    (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    average population depth (pd edges length required) =
      ∑ e ∈ edges, length e * hitProbability population depth (required e) := by
  unfold average pd
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro e he
  rw [← mul_sum, mul_div_assoc, ← hit_probability]
  rfl

theorem pd_second_moment (population : Finset Mark) (depth : ℕ) (edges : Finset Edge)
    (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    average population depth (fun s => (pd edges length required s) ^ 2) =
      ∑ e ∈ edges, ∑ f ∈ edges,
        length e * length f * hitProbability population depth (required e ++ required f) := by
  have expand (s : Finset Mark) :
      (pd edges length required s) ^ 2 =
        ∑ e ∈ edges, ∑ f ∈ edges,
          length e * length f * hits s (required e ++ required f) := by
    rw [pow_two, pd, sum_mul]
    apply sum_congr rfl
    intro e he
    rw [mul_sum]
    apply sum_congr rfl
    intro f hf
    rw [hits_append]
    ring
  unfold average
  simp_rw [expand]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro e he
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro f hf
  rw [← mul_sum, mul_div_assoc, ← hit_probability]
  rfl

theorem held_out_coverage {Category : Type*} [DecidableEq Category] (population : Finset Mark)
    (category : Mark → Category) (depth : ℕ) :
    heldOutCoverage population category depth =
      1 - (∑ held ∈ population,
        (((population.card - (sameCategory population category held).card).choose depth : ℕ) : ℚ) /
          ((population.card - 1).choose depth : ℚ)) / (population.card : ℚ) := by
  unfold heldOutCoverage
  congr 2
  apply sum_congr rfl
  intro held hh
  have holdIn : held ∈ sameCategory population category held := by
    simp [sameCategory, hh]
  have subset : sameCategory population category held ⊆ population := filter_subset _ _
  have eqSet : population.erase held \ sameCategory population category held =
      population \ sameCategory population category held := by
    ext mark
    by_cases eq : mark = held
    · subst mark
      simp [holdIn]
    · simp [eq]
  rw [avoid_probability, avoidProbability, eqSet, card_sdiff_of_subset subset, card_erase_of_mem hh]

theorem pd_variance (population : Finset Mark) (depth : ℕ) (feasible : depth ≤ population.card)
    (edges : Finset Edge) (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    let mean := ∑ e ∈ edges, length e * hitProbability population depth (required e)
    average population depth (fun s => (pd edges length required s - mean) ^ 2) =
      (∑ e ∈ edges, ∑ f ∈ edges,
        length e * length f * hitProbability population depth (required e ++ required f)) -
        mean ^ 2 := by
  let mean := ∑ e ∈ edges, length e * hitProbability population depth (required e)
  change average population depth (fun s => (pd edges length required s - mean) ^ 2) = _
  have expand (s : Finset Mark) : (pd edges length required s - mean) ^ 2 =
      (pd edges length required s) ^ 2 - 2 * mean * pd edges length required s + mean ^ 2 := by
    ring
  have constant (c : ℚ) : average population depth (fun _ => c) = c := by
    have nz : (population.card.choose depth : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos feasible).ne'
    simp [average, nz]
  have linear : average population depth (fun s => (pd edges length required s - mean) ^ 2) =
      average population depth (fun s => (pd edges length required s) ^ 2) -
        2 * mean * average population depth (pd edges length required) +
        average population depth (fun _ => mean ^ 2) := by
    unfold average
    simp_rw [expand]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc]
  rw [linear, pd_second_moment, pd_mean, constant]
  change _ - 2 * mean * mean + mean ^ 2 = _ - mean ^ 2
  ring

theorem coverage_interpolation (low high target : ℚ) (h : low < high)
    (lo : low ≤ target) (hi : target ≤ high) :
    0 ≤ coverageWeight low high target ∧ coverageWeight low high target ≤ 1 ∧
      mix (coverageWeight low high target) low high = target := by
  have h₀ : 0 < high - low := sub_pos.mpr h
  refine ⟨div_nonneg (sub_nonneg.mpr lo) h₀.le, ?_, ?_⟩
  · apply (div_le_iff₀ h₀).2
    linarith
  · unfold coverageWeight mix
    field_simp
    ring

theorem mixture_variance (t mean₀ mean₁ second₀ second₁ : ℚ) :
    mix t second₀ second₁ - (mix t mean₀ mean₁) ^ 2 =
      mix t (second₀ - mean₀ ^ 2) (second₁ - mean₁ ^ 2) +
        t * (1 - t) * (mean₁ - mean₀) ^ 2 := by
  unfold mix
  ring

end PDCoverage
