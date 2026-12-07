module
public import Mathlib
public noncomputable section
namespace LcsNullTail

abbrev Word := List ℕ

def words (q n : ℕ) : List Word :=
  Nat.rec [[]] (fun _ previous =>
    previous.flatMap fun x => (List.range q).map fun a => x ++ [a]) n

def common (x y : Word) (l : ℕ) : Prop :=
  ∃ w : Word, w.length = l ∧ w.Sublist x ∧ w.Sublist y

def lessCount (q n N l : ℕ) : ℕ := by
  classical
  exact ((words q n).flatMap fun x =>
    (words q N).filter fun y => decide (¬common x y l)).length

/-- Distinct length-l subsequences of the first word. -/
def patterns (x : Word) (l : ℕ) : List Word :=
  (x.sublists.filter (fun w => w.length == l)).eraseDups

def consume (a : ℕ) (w : Word) : Word :=
  List.casesOn w [] fun b rest => if a = b then rest else b :: rest

def survival (q : ℕ) (R : List Word) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => List Word → ℕ)
    (fun residual => bif residual.contains [] then 0 else 1)
    (fun _ previous residual => bif residual.contains [] then 0 else
      ((List.range q).map fun a => previous (residual.map (consume a))).sum) N R

end LcsNullTail

namespace LcsNullTailChallenge
open LcsNullTail

theorem finite_null_cdf (q n N l : ℕ) (hq : 0 < q) (hl : 1 ≤ l) (hn : l ≤ n) (hN : n ≤ N) :
    lessCount q n N l = ((words q n).map (fun x => survival q (patterns x l) N)).sum := by
  sorry

end LcsNullTailChallenge
