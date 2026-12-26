module
public import LocationMetric.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal
variable {α : Type} [DecidableEq α]

namespace LocationExample

/-- The minimum charge through at most the first n columns. -/
def prefixBound (s : Spacing) : ℕ → ℕ → List Bool → List Bool → ℝ≥0
  | 0, _, _, _ => 0
  | _+1, _, [], [] => 0
  | n+1, r, [], _ :: ys => 1 + s r + prefixBound s n 0 [] ys
  | n+1, r, _ :: xs, [] => 1 + s r + prefixBound s n 0 xs []
  | n+1, r, a :: xs, b :: ys =>
      min (if a = b then prefixBound s n (r+1) xs ys else 1 + s r + prefixBound s n 0 xs ys)
        (min (1 + s r + prefixBound s n 0 xs (b :: ys))
          (1 + s r + prefixBound s n 0 (a :: xs) ys))

lemma bound (s : Spacing) (n r : ℕ) (cs : List (Column Bool))
    (ok : ∀ c ∈ cs, c ≠ (none, none)) :
    prefixBound s n r (cs.filterMap Prod.fst) (cs.filterMap Prod.snd) ≤
      costFrom unitPrice s r cs := by
  induction n generalizing r cs with
  | zero => simp [prefixBound]
  | succ n ih =>
    cases cs with
    | nil => simp [prefixBound,costFrom]
    | cons c cs =>
      obtain ⟨a,b⟩ := c
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
      have paid := add_le_add_right (ih 0 cs tail) (1+s r)
      cases a with
      | none =>
        cases b with
        | none => exact (head rfl).elim
        | some b =>
          simp only [List.filterMap_cons,costFrom,unitPrice,reduceCtorEq,ite_false]
          cases hx : cs.filterMap Prod.fst with
          | nil => simpa [prefixBound,hx] using paid
          | cons a xs =>
            rw [prefixBound]
            exact (min_le_of_right_le (min_le_of_right_le (by simpa [hx] using paid)))
      | some a =>
        cases b with
        | none =>
          simp only [List.filterMap_cons,costFrom,unitPrice,reduceCtorEq,ite_false]
          cases hy : cs.filterMap Prod.snd with
          | nil => simpa [prefixBound,hy] using paid
          | cons b ys =>
            rw [prefixBound]
            exact (min_le_of_right_le (min_le_of_left_le (by simpa [hy] using paid)))
        | some b =>
          simp only [List.filterMap_cons,costFrom,unitPrice,Option.some.injEq,prefixBound]
          apply min_le_of_left_le
          by_cases h : a = b
          · simpa [h] using ih (r+1) cs tail
          · simpa [h] using paid

lemma exactValue (s : Spacing) (x y : List Bool) (v : ℝ≥0)
    (cs : List (Column Bool)) (ok : IsAlignment x y cs)
    (attains : cost unitPrice s cs = v) (n : ℕ) (low : v ≤ prefixBound s n 0 x y) :
    distance unitPrice s x y = (v : ℝ≥0∞) := by
  apply le_antisymm
  · exact sInf_le ⟨cs,ok,congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) attains.symm⟩
  · apply le_sInf
    rintro _ ⟨xs,⟨rfl,rfl,h⟩,rfl⟩
    exact ENNReal.coe_le_coe.mpr (low.trans (bound s n 0 xs h))

end LocationExample

/-- Proposition 3, with false and true representing A and B. -/
theorem location_example :
    distance unitPrice (fun r => 2 + r) [false, false] [true, false] = 3 ∧
    distance unitPrice (fun r => 2 + r) [false, false] [false, true] = 4 ∧
    distance unitPrice nonmonotoneSpacing [] [false, false] = 6 ∧
    distance unitPrice nonmonotoneSpacing [] [false] = 3 ∧
    distance unitPrice nonmonotoneSpacing [false] [false, false] = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [LocationExample.exactValue _ _ _ 3 [(some false,some true),(some false,some false)]
      (by unfold IsAlignment; decide) (by norm_num [cost,costFrom,unitPrice])
      2 (by norm_num [LocationExample.prefixBound,min_def])]
    norm_num
  · rw [LocationExample.exactValue _ _ _ 4 [(some false,some false),(some false,some true)]
      (by unfold IsAlignment; decide) (by norm_num [cost,costFrom,unitPrice])
      3 (by norm_num [LocationExample.prefixBound,min_def])]
    norm_num
  · rw [LocationExample.exactValue _ _ _ 6 [(none,some false),(none,some false)]
      (by unfold IsAlignment; decide) (by norm_num [cost,costFrom,unitPrice,nonmonotoneSpacing])
      2 (by norm_num [LocationExample.prefixBound,min_def,nonmonotoneSpacing])]
    norm_num
  · rw [LocationExample.exactValue _ _ _ 3 [(none,some false)]
      (by unfold IsAlignment; decide) (by norm_num [cost,costFrom,unitPrice,nonmonotoneSpacing])
      2 (by norm_num [LocationExample.prefixBound,min_def,nonmonotoneSpacing])]
    norm_num
  · rw [LocationExample.exactValue _ _ _ 1 [(some false,some false),(none,some false)]
      (by unfold IsAlignment; decide) (by norm_num [cost,costFrom,unitPrice,nonmonotoneSpacing])
      2 (by norm_num [LocationExample.prefixBound,min_def,nonmonotoneSpacing])]
    norm_num

end LocationMetric
