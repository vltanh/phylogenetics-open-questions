module
public import LocalAlignmentRegions.Best
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

def exampleMatrix (S : Finset (Item k)) : Scores k
  | none, none => 2 * ((pairs k).length : ℝ) + 1
  | some i, some j => if (min i j, max i j) ∈ S then -1 else -3
  | _, _ => -3

theorem exampleCell (S : Finset (Item k)) : ScoreCell S (exampleMatrix S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    cases a <;> cases b <;> simp [exampleMatrix,min_comm,max_comm]
  · simp [exampleMatrix]
  · intro a b h
    cases a <;> cases b <;> simp [exampleMatrix] at h ⊢
    split <;> norm_num
  · intro i j le
    simp only [exampleMatrix, min_eq_left le, max_eq_right le]
    split <;> norm_num

theorem openCell {k : ℕ} (S : Finset (Fin k × Fin k)) :
    IsOpen {s : {t : Scores k // ∀ a b, t a b = t b a} | ScoreCell S s.val} := by
  let Space := {t : Scores k // ∀ a b, t a b = t b a}
  have cont (i j : Letter k) : Continuous (fun t : Space => t.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
  rw [isOpen_iff_mem_nhds]
  intro s hs
  change ScoreCell S s.val at hs
  change ∀ᶠ t : Space in nhds s, ScoreCell S t.val
  refine Filter.Eventually.and (Filter.Eventually.of_forall (fun t => t.property)) ?_
  refine Filter.Eventually.and ((cont none none).continuousAt.eventually
    (lt_mem_nhds hs.2.1)) ?_
  apply Filter.Eventually.and
  · refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases h : i ≠ none ∨ j ≠ none
    · have e := (cont i j).continuousAt (x := s) |>.eventually
        (gt_mem_nhds (hs.2.2.1 i j h))
      exact e.mono fun _ lt _ => lt
    · exact Filter.Eventually.of_forall fun _ p => (h p).elim
  · refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases le : i ≤ j
    · have e := hs.2.2.2 i j le
      by_cases mem : (i,j) ∈ S
      · simp only [mem, ite_true] at e ⊢
        exact ((cont _ _).continuousAt (x := s) |>.eventually
          (lt_mem_nhds e)).mono fun _ h _ => h
      · simp only [mem, ite_false] at e ⊢
        exact ((cont _ _).continuousAt (x := s) |>.eventually
          (gt_mem_nhds e)).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ p => (le p).elim

theorem conditions {S : Finset (Item k)} {s : Scores k} (h : ScoreCell S s) :
    AnchorScores s ∧ ∀ a ∈ pairs k, sub s a ≠ -2 ∧ (-2 < sub s a ↔ a ∈ S) := by
  refine ⟨⟨h.1,h.2.1,fun a b p => (h.2.2.1 a b p).le⟩,?_⟩
  rintro ⟨i,j⟩ m
  have e := h.2.2.2 i j ((listed _).mp m)
  by_cases b : (i,j) ∈ S <;> simp [b,sub] at e ⊢ <;> constructor <;> linarith

theorem chosen {S : Finset (Item k)} {s : Scores k} (h : ScoreCell S s) :
    Selects S (plan s (pairs k)) := by
  intro i j le
  have m : (i,j) ∈ pairs k := (listed _).mpr le
  rw [counted s _ (fun a ha => (listed _).mp ha) i j le]
  simp only [((conditions h).2 _ m).2,
    List.count_eq_one_of_mem (distinct k) m]

theorem unique {S : Finset (Item k)} {s : Scores k} (h : ScoreCell S s)
    (p : Alignment k) (win : Optimal s p) : SameSummary (plan s (pairs k)) p := by
  obtain ⟨a,b⟩ := conditions h
  obtain ⟨eq,f,_⟩ := anyBest s a win
  exact (bestFit s _ p f).2 (fun i hi => (b i hi).1) eq

theorem every_subset_has_cell {k : ℕ} (_hk : 1 ≤ k) (S : Finset (Fin k × Fin k))
    (_ordered : ∀ p ∈ S, p.1 ≤ p.2) :
    (∃ s, ScoreCell S s) ∧
    ∀ s, ScoreCell S s →
      ∃ path, Optimal s path ∧ Selects S path ∧
        ∀ other, Optimal s other → SameSummary path other := by
  exact ⟨⟨_,exampleCell S⟩, fun s h =>
    ⟨_,optimalPlan s (conditions h).1,chosen h,unique h⟩⟩

end LocalAlignmentRegions
