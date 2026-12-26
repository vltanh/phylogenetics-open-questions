module
public import ClockRegions.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset

private lemma coverage_sum {L P D : Type*} [Fintype L] [Fintype P] [Fintype D]
    (mass : D → ℝ) (hmass : ∀ d, 0 ≤ mass d)
    (ok : D → L → P → Prop) (good : D → Prop)
    (membership : ∀ d, (∀ j p, ok d j p) → good d) :
    (∑ d, mass d) ≤ eventMass mass good +
      ∑ j, ∑ p, eventMass mass (fun d => ¬ ok d j p) := by
  classical
  let miss := fun d j p => if ¬ ok d j p then mass d else 0
  have missed :
      (∑ j, ∑ p, eventMass mass (fun d => ¬ ok d j p)) =
        ∑ d, ∑ j, ∑ p, miss d j p := by
    calc
      _ = ∑ j, ∑ d, ∑ p, miss d j p := by
        apply sum_congr rfl
        intro j _
        simp only [eventMass, sum_filter, miss]
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro p _
        by_cases h : ok d j p <;> simp [h]
      _ = _ := sum_comm
  rw [missed, eventMass, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro d _
  have nn (j : L) (p : P) : 0 ≤ miss d j p := ite_nonneg (hmass d) le_rfl
  have block (j : L) : 0 ≤ ∑ p, miss d j p := sum_nonneg fun p _ => nn j p
  by_cases h : good d
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => block j)
  rw [ite_eq_right h, zero_add]
  have absent : ¬ ∀ j p, ok d j p := fun all => h (membership d all)
  push Not at absent
  obtain ⟨j,p,hp⟩ := absent
  calc
    mass d = miss d j p := (ite_eq_left hp).symm
    _ ≤ ∑ q, miss d j q := single_le_sum (fun q _ => nn j q) (mem_univ p)
    _ ≤ ∑ i, ∑ q, miss d i q := single_le_sum (fun i _ => block i) (mem_univ j)

theorem coverage_bound {L V P D : Type*} [Fintype L] [Fintype P] [Fintype D]
    (T : TreeChart V P) (h : V → ℝ) (b rates : L → ℝ)
    (I : D → L → P → MatchInterval) (mass : D → ℝ) (errors : L → P → ℝ) (α : ℝ)
    (hmass : ∀ d : D, 0 ≤ mass d) (htotal : (∑ d : D, mass d) = 1)
    (hmarginal : ∀ (j : L) (p : P),
      eventMass mass (fun d =>
        ¬ (I d j p).Contains (matchProbability (b j) (rates j * T.pairAges h p)))
        ≤ errors j p)
    (hbudget : (∑ j : L, ∑ p : P, errors j p) ≤ α)
    (membership : ∀ d, (∀ j p, (I d j p).Contains
      (matchProbability (b j) (rates j * T.pairAges h p))) → JointRegion T h b (I d)) :
    1 - α ≤ eventMass mass (fun d => JointRegion T h b (I d)) := by
  have bound := coverage_sum mass hmass
    (fun d j p => (I d j p).Contains (matchProbability (b j) (rates j * T.pairAges h p)))
    (fun d => JointRegion T h b (I d)) membership
  rw [htotal] at bound
  apply sub_le_iff_le_add.mpr
  apply bound.trans
  refine add_le_add le_rfl (le_trans ?_ hbudget)
  exact sum_le_sum fun j _ => sum_le_sum fun p _ => hmarginal j p

end ClockRegions
