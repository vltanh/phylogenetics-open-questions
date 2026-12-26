module
public import LocalAlignmentRegions.Choice
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

theorem floorScore (s : Scores k) (ts : List (Item k)) :
    -2 * (ts.length : ℝ) ≤ (ts.map fun a => max (sub s a) (-2)).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    push_cast
    linarith [le_max_right (sub s a) (-2)]

theorem dominates (s : Scores k) (h : AnchorScores s) (p : Alignment k)
    (loss : hits p ≤ (pairs k).length) : value s p < value s (plan s (pairs k)) := by
  have lb := floorScore s (pairs k)
  have m := h.2.1
  have pos : 0 ≤ s none none := le_trans (by positivity) m.le
  have a := mul_le_mul_of_nonneg_right
    (show (hits p : ℝ) ≤ (pairs k).length by exact_mod_cast loss) pos
  rw [formulaPlan,formula]
  linarith [ceilingScore s h p]

theorem optimalPlan (s : Scores k) (h : AnchorScores s) : Optimal s (plan s (pairs k)) := by
  refine ⟨legal s,fun p loc => ?_⟩
  by_cases loss : hits p ≤ (pairs k).length
  · exact (dominates s h p loss).le
  obtain ⟨a,b,c,_⟩ := force p loc (by omega)
  exact (bestFit s (pairs k) p ⟨a,b,c⟩).1

theorem anyBest (s : Scores k) (h : AnchorScores s) {p : Alignment k} (win : Optimal s p) :
    value s p = value s (plan s (pairs k)) ∧ Fits (pairs k) p ∧
    hits p = (pairs k).length + 1 := by
  have lower := win.2 _ (legal s)
  have ok := (optimalPlan s h).2 _ win.1
  have ge : (pairs k).length + 1 ≤ hits p := by
    by_contra! ne
    exact (dominates s h p (by omega)).not_ge lower
  obtain ⟨a,b,c,d⟩ := force p win.1 ge
  exact ⟨le_antisymm ok lower,⟨a,b,c⟩,d⟩

theorem compact_formula {k : ℕ} (_hk : 1 ≤ k) (s : Scores k) (h : AnchorScores s) :
    (∃ path, Optimal s path) ∧
    (∀ path, Optimal s path →
      value s path = compactScore s ∧ pairCount path none none = (pairs k).length + 1) := by
  refine ⟨⟨_, optimalPlan s h⟩,fun p win => ?_⟩
  obtain ⟨e,_,g⟩ := anyBest s h win
  exact ⟨by rw [e, formulaPlan, matchFormula],g⟩

theorem counted (s : Scores k) (ts : List (Item k))
    (ord : ∀ p ∈ ts, p.1 ≤ p.2) (i j : Fin k) (le : i ≤ j) :
    pairCount (plan s ts) (some i) (some j) =
      if -2 < sub s (i,j) then ts.count (i,j) else 0 := by
  induction ts with
  | nil => simp [plan,pairCount,mark]
  | cons a ts ih =>
    specialize ih (fun p hp => ord p (by simp [hp]))
    have ordered := ord a (by simp)
    have same : ((a.1 = i ∧ a.2 = j) ∨ (a.1 = j ∧ a.2 = i)) ↔ a = (i,j) := by
      obtain ⟨u,v⟩ := a
      simp at ordered ⊢
      omega
    rw [plan, pick, List.count_cons]
    split
    next h =>
      by_cases e : a = (i,j)
      · subst a
        simp [along,mark,pairCount, h] at ih ⊢
        exact ih
      · simp [along,mark,pairCount,same,e] at ih ⊢
        exact ih
    next h =>
      by_cases e : a = (i,j)
      · subst a
        simp [across,mark,pairCount,h] at ih ⊢
        exact ih
      · simp [across,mark,pairCount,e] at ih ⊢
        exact ih

end LocalAlignmentRegions
