module
public import HomologyChoice.Measures
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem rank_count (t : I → ℝ) (k : ℕ) :
    (univ.filter (fun i => HomologyChoice.rank t i ≤ k)).card ≤ k := by
  let S := univ.filter (fun i => HomologyChoice.rank t i ≤ k)
  change S.card ≤ k
  rcases S.eq_empty_or_nonempty with e | h
  · simp [e]
  obtain ⟨i,hi,low⟩ := exists_min_image S t h
  refine (card_le_card ?_).trans (mem_filter.mp hi).2
  intro j hj
  exact mem_filter.mpr ⟨mem_univ j,low j hj⟩

theorem monte_carlo (p : X → ℝ) (hp : law p) (t : X → I → ℝ) (i : I) (k : ℕ)
    (exch : ∀ j, mean p (indicator (fun x => HomologyChoice.rank (t x) j ≤ k)) =
      mean p (indicator (fun x => HomologyChoice.rank (t x) i ≤ k))) :
    (Fintype.card I : ℝ) * mean p (indicator (fun x => HomologyChoice.rank (t x) i ≤ k))
      ≤ k := by
  calc
    _ = ∑ j, mean p (indicator (fun x => HomologyChoice.rank (t x) j ≤ k)) := by
      simp_rw [exch]
      simp
    _ ≤ ∑ x, p x * (k : ℝ) := by
      unfold mean
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hp.1 x)
      calc
        _ = ∑ j, if HomologyChoice.rank (t x) j ≤ k then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro j _
          by_cases h : HomologyChoice.rank (t x) j ≤ k <;> simp [indicator,h]
        _ ≤ k := by
          rw [sum_boole]
          exact Nat.cast_le.mpr (rank_count (t x) k)
    _ = k := by rw [← sum_mul, show ∑ x, p x = 1 from hp.2, one_mul]

theorem per_query (p : X → ℝ) (hp : law p) (t : Y → X → I → ℝ) (i : I) (k : ℕ)
    (exch : ∀ y j, mean p (indicator (fun x => HomologyChoice.rank (t y x) j ≤ k)) =
      mean p (indicator (fun x => HomologyChoice.rank (t y x) i ≤ k))) :
    (Fintype.card I : ℝ) * mean p (fun x => ∑ y,
        indicator (fun z => HomologyChoice.rank (t y z) i ≤ k) x) ≤
      (Fintype.card Y : ℝ) * k := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  have e : (Fintype.card Y : ℝ) * k = ∑ _ : Y, (k:ℝ) := by simp
  rw [e]
  apply sum_le_sum
  intro y _
  simpa only [mean, mul_sum] using monte_carlo p hp (t y) i k (exch y)

end HomologyChoice
