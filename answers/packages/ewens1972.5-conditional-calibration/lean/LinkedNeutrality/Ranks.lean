module
public import LinkedNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem conservative (p t : X → ℝ) (nn : ∀ x, 0 ≤ p x)
    (α : ℝ) (lo : 0 ≤ α) :
    mean p (indicator (fun x => tail p t x ≤ α)) ≤ α := by
  let S := univ.filter (fun x => tail p t x ≤ α)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx,low⟩ := exists_min_image S t h
    refine le_trans ?_ (mem_filter.mp hx).2
    apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (nn y)
    by_cases hy : tail p t y ≤ α
    · have le := low y (mem_filter.mpr ⟨mem_univ y,hy⟩)
      simp [indicator,hy,le]
    · simp [indicator,hy]
      exact ite_nonneg zero_le_one le_rfl
  · have none (x : X) : ¬ tail p t x ≤ α :=
      fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩⟩
    simpa [mean,indicator,none] using lo

theorem rank_count (t : I → ℝ) (k : ℕ) :
    (univ.filter (fun i => LinkedNeutrality.rank t i ≤ k)).card ≤ k := by
  let S := univ.filter (fun i => LinkedNeutrality.rank t i ≤ k)
  change S.card ≤ k
  rcases S.eq_empty_or_nonempty with e | h
  · simp [e]
  obtain ⟨i,hi,low⟩ := exists_min_image S t h
  refine (card_le_card ?_).trans (mem_filter.mp hi).2
  intro j hj
  exact mem_filter.mpr ⟨mem_univ j,low j hj⟩

theorem monte_carlo (p : X → ℝ) (hp : prob p) (t : X → I → ℝ) (i : I) (k : ℕ)
    (exch : ∀ j, mean p (indicator (fun x => LinkedNeutrality.rank (t x) j ≤ k)) =
      mean p (indicator (fun x => LinkedNeutrality.rank (t x) i ≤ k))) :
    (Fintype.card I : ℝ) * mean p (indicator (fun x => LinkedNeutrality.rank (t x) i ≤ k))
      ≤ k := by
  calc
    _ = ∑ j, mean p (indicator (fun x => LinkedNeutrality.rank (t x) j ≤ k)) := by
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
        _ = ∑ j, if LinkedNeutrality.rank (t x) j ≤ k then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro j _
          by_cases h : LinkedNeutrality.rank (t x) j ≤ k <;> simp [indicator,h]
        _ ≤ k := by
          rw [sum_boole]
          exact Nat.cast_le.mpr (rank_count (t x) k)
    _ = k := by rw [← sum_mul, show ∑ x, p x = 1 from hp.2, one_mul]

end LinkedNeutrality
