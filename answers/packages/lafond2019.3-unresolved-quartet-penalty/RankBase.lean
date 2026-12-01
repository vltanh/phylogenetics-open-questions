module
public import Mathlib.Tactic

@[expose] public section
namespace QuartetPenalty
open Finset

inductive Outcome | forward | backward | third | star
deriving DecidableEq, Repr, Fintype

def record (p : ℚ) (before : Bool) : Outcome→ℚ
  | .forward => if before then 0 else 1
  | .backward => if before then 1 else 0
  | .third => 1
  | .star => p

def comparison (x y : ℤ) : Outcome := if x<y then .forward else if y<x then .backward else .star
def pairCost (p:ℚ) (before:Bool) (x y:ℤ) := record p before (comparison x y)

theorem record_nonneg (p:ℚ) (hp:0≤p) (b:Bool) (o:Outcome) : 0≤record p b o := by
  cases b <;> cases o <;> simp [record,hp]

theorem record_le (p:ℚ) (b:Bool) (o:Outcome) : record p b o≤max 1 p := by
  have z : (0:ℚ)≤max 1 p := (by norm_num : (0:ℚ)≤1).trans (le_max_left _ _)
  cases b <;> cases o <;> simp [record,z]

theorem weak_slice (p:ℚ) (hp:p≤1) (before:Bool) (x y:ℤ) (o:Outcome)
    (lt:x<y → o=.forward) (gt:y<x → o=.backward) (eq:x=y → o=.third ∨ o=.star) :
    pairCost p before x y≤record p before o := by
  rcases lt_trichotomy x y with less|same|more
  · simp [pairCost,comparison,less,lt less]
  · subst y; rcases eq rfl with rfl|rfl <;> simp [pairCost,comparison,record,hp]
  · simp [pairCost,comparison,more,not_lt_of_gt more,gt more]

/-- Forward and reverse tie-breakers use the same strict comparison across
buckets; inside a bucket they incur exactly one mistake between them. -/
theorem strict_slice (p:ℚ) (hp:1≤2*p) (b:Bool) (x y:ℤ) (o:Outcome)
    (lt:x<y → o=.forward) (gt:y<x → o=.backward) (eq:x=y → o=.third ∨ o=.star)
    (t:Bool) :
    (if x=y then (record p b (if t then .forward else .backward) +
      record p b (if t then .backward else .forward)) else 2*pairCost p b x y) ≤ 2*record p b o := by
  rcases lt_trichotomy x y with less|same|more
  · simp [ne_of_lt less,pairCost,comparison,less,lt less]
  · subst y; rcases eq rfl with rfl|rfl <;> cases b <;> cases t <;> simp [record] <;> linarith
  · simp [ne_of_gt more,pairCost,comparison,more,not_lt_of_gt more,gt more]

end QuartetPenalty
