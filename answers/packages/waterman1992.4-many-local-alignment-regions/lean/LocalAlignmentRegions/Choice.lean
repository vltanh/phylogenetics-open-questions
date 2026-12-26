module
public import LocalAlignmentRegions.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

def sub (s : Scores k) (a : Item k) := s (some a.1) (some a.2)

def pick (s : Scores k) (a : Item k) : Alignment k :=
  if -2 < sub s a then along a else across a

def plan (s : Scores k) : List (Item k) → Alignment k
  | [] => [mark]
  | a :: ts => (mark :: pick s a) ++ plan s ts

def formula (s : Scores k) (ts : List (Item k)) :=
  (ts.length + 1 : ℝ) * s none none + (ts.map fun a => max (sub s a) (-2)).sum

theorem matchFormula (s : Scores k) : formula s (pairs k) = compactScore s := by
  simp [formula, compactScore,sub]

theorem fits_plan (s : Scores k) (ts : List (Item k)) : Fits ts (plan s ts) := by
  induction ts with
  | nil => simp [plan,Fits,mark,leftPart,rightPart,withMarkers,Clean]
  | cons a ts ih =>
    unfold Fits at ih ⊢
    rw [plan,pick]
    simp [leftPart,rightPart,withMarkers] at ih
    split <;> simp [along,across,mark,leftPart,rightPart,ih,withMarkers] <;>
      exact ⟨ih.1, ih.2.1⟩

theorem legal (s : Scores k) : IsLocal (leftWord k) (rightWord k) (plan s (pairs k)) := by
  have f := fits_plan s (pairs k)
  exact ⟨[],[],[],[], by simp [f.1,leftWord], by simp [f.2.1,rightWord]⟩

theorem value_append (s : Scores k) (p q : Alignment k) :
    value s (p ++ q) = value s p + value s q := by simp [value]

theorem merge {p q r t : Alignment k} (a : SameSummary p q) (b : SameSummary r t) :
    SameSummary (p ++ r) (q ++ t) := by
  obtain ⟨u,v⟩ := a
  obtain ⟨w,z⟩ := b
  simp only [SameSummary,gapCount,pairCount,List.filter_append,List.length_append] at *
  exact ⟨congrArg₂ _ u w,fun i j => congrArg₂ _ (v i j) (z i j)⟩

theorem reflexive (p : Alignment k) : SameSummary p p := ⟨rfl,fun _ _ => rfl⟩

theorem value_pick (s : Scores k) (a : Item k) :
    value s (mark :: pick s a) = s none none + max (sub s a) (-2) := by
  rw [pick]
  split
  next h => rw [max_eq_left h.le]; simp [mark,along,value,sub]
  next h => rw [max_eq_right (le_of_not_gt h)]; simp [mark,across,value]; ring

theorem compare (s : Scores k) (a : Item k) (w : Alignment k)
    (caseW : w = along a ∨ w = across a ∨ w = back a) :
    value s (mark :: w) ≤ value s (mark :: pick s a) ∧
    (sub s a ≠ -2 → value s (mark :: w) = value s (mark :: pick s a) →
      SameSummary (mark :: pick s a) (mark :: w)) := by
  have hv : value s (mark :: along a) = s none none + sub s a := by
    simp [mark,along,sub,value]
  have ha : value s (mark :: across a) = s none none + -2 := by
    simp [mark,across,value]; ring
  have hb : value s (mark :: back a) = s none none + -2 := by
    simp [mark,back,value]; ring
  have tie : SameSummary (mark :: across a) (mark :: back a) := by
    simp [SameSummary,mark,across,back,gapCount,pairCount,List.filter_cons]
  rw [pick]
  split <;> rcases caseW with rfl | rfl | rfl <;>
    simp only [hv,ha,hb] <;> constructor
  all_goals first | linarith | intro ne eq
  all_goals first | exact tie | exact reflexive _ | exfalso; apply ne; linarith

theorem formulaPlan (s : Scores k) (ts : List (Item k)) :
    value s (plan s ts) = formula s ts := by
  induction ts with
  | nil => simp [plan,formula,value,mark]
  | cons a ts ih =>
    rw [plan,value_append,ih,value_pick]
    simp [formula]
    ring

theorem bestFit (s : Scores k) (ts : List (Item k)) (p : Alignment k) (f : Fits ts p) :
    value s p ≤ value s (plan s ts) ∧
    ((∀ a ∈ ts, sub s a ≠ -2) → value s p = value s (plan s ts) →
      SameSummary (plan s ts) p) := by
  induction ts generalizing p with
  | nil =>
    rw [emptyFit p f,plan]
    exact ⟨le_rfl,fun _ _ => reflexive _⟩
  | cons a ts ih =>
    obtain ⟨w,r,c,rfl,h⟩ := peel _ _ _ f
    obtain ⟨l,eq⟩ := compare s a w c
    obtain ⟨u,v⟩ := ih r h
    rw [plan,value_append,value_append]
    refine ⟨add_le_add l u,fun strict e => merge (eq (strict _ (by simp)) (by linarith)) ?_⟩
    exact v (fun b hb => strict b (by simp [hb])) (by linarith)

end LocalAlignmentRegions
