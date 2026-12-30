module

public import LocusQuartets.RootModel
import Mathlib.Tactic.Ring

@[expose] public section

namespace LocusQuartets.Root

private theorem present_le (m s : ℕ) : present m s ≤ 1 := by
  unfold present
  split <;> omega

theorem colors_le (p : Pattern) (m : ℕ) : colors p m ≤ 4 := by
  unfold colors
  have := present_le m p.x
  have := present_le m p.y
  have := present_le m p.z
  have := present_le m p.w
  omega

private theorem present_sub (a b s : ℕ) : present a s ≤ present (a ||| b) s := by
  simp only [present, Nat.and_or_distrib_right, beq_iff_eq, Nat.or_eq_zero_iff]
  split <;> split <;> simp_all

theorem colors_left (p : Pattern) (a b : ℕ) : colors p a ≤ colors p (a ||| b) := by
  unfold colors
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (present_sub _ _ _)
    (present_sub _ _ _)) (present_sub _ _ _)) (present_sub _ _ _)

theorem colors_right (p : Pattern) (a b : ℕ) : colors p b ≤ colors p (a ||| b) := by
  rw [Nat.or_comm]
  exact colors_left p b a

theorem spec_colors {p : Pattern} {a b : ℕ} (h : spec p a b = true) :
    colors p (a ||| b) = colors p a + colors p b := by
  simp only [spec, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem spec_swap (p : Pattern) (a b : ℕ) : spec p b a = spec p a b := by
  rw [spec, spec, Nat.or_comm b a, Nat.add_comm (colors p b), Bool.or_comm]

def factor (agg : Bool) (w : ℕ) : ℕ := if agg then 1 else w

/-- Multiplicity of the eligible outside colors enters only the exclusion count. -/
theorem score_scale (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    score p agg s t e w = factor agg w * score p agg s t e 1 := by
  induction t generalizing e w with
  | leaf => simp [score]
  | join l r l_ih r_ih =>
    simp only [score]
    split
    · rw [l_ih _ (w * _), r_ih _ (w * _), l_ih _ (1 * _), r_ih _ (1 * _)]
      split <;> cases agg <;> simp only [factor, Bool.false_eq_true, ite_true, ite_false] <;> ring
    · rw [l_ih e w, r_ih e w, Nat.left_distrib]

/-- An anchor requires four available colors, counting both its descendants
and the eligible outside colors. -/
theorem score_incomplete (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ)
    (h : colors p t.mask + e < 4) : score p agg s t e w = 0 := by
  induction t generalizing e w with
  | leaf => rfl
  | join l r l_ih r_ih =>
    simp only [Tree.mask] at h
    simp only [score]
    split
    next hs =>
      rw [spec_colors hs] at h
      have none : accepts p s l.mask r.mask e = false := by
        apply Bool.eq_false_iff.mpr
        intro hn
        simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hn
        omega
      rw [none, l_ih _ _ (by omega), r_ih _ _ (by omega)]
      rfl
    next =>
      have := colors_left p l.mask r.mask
      have := colors_right p l.mask r.mask
      rw [l_ih _ _ (by omega), r_ih _ _ (by omega)]

/-- Give each absent color a single eligible outside copy. For a three-color
subtree this counts ingroup triples with one external mark. -/
def complete (p : Pattern) (agg : Bool) (s : Split) (t : Tree) : ℕ :=
  score p agg s t (4 - colors p t.mask) 1

/-- Contribution at a speciation fork with all missing colors available. -/
def localVote (p : Pattern) (agg : Bool) (s : Split) (a b : ℕ) : ℕ :=
  if spec p a b && accepts p s a b (4 - colors p (a ||| b))
  then factor agg (choices p a * choices p b)
  else 0

/-- At a duplication the sibling supplies no outside marks. All parental
colors must therefore persist on the side containing the anchor. -/
def carry (p : Pattern) (agg : Bool) (a b : ℕ) : ℕ :=
  if spec p a b then factor agg (choices p b)
  else if colors p a == colors p (a ||| b) then 1 else 0

private theorem dup_subtree (p : Pattern) (agg : Bool) (s : Split) (l : Tree) (b : ℕ)
    (hs : spec p l.mask b ≠ true) :
    score p agg s l (4 - colors p (l.mask ||| b)) 1 =
      carry p agg l.mask b * complete p agg s l := by
  simp only [carry, ite_eq_right hs, beq_iff_eq, complete]
  split
  next h => rw [h, one_mul]
  next h =>
    have := colors_left p l.mask b
    have := colors_le p (l.mask ||| b)
    rw [zero_mul, score_incomplete _ _ _ _ _ _ (by omega)]

theorem complete_join (p : Pattern) (agg : Bool) (s : Split) (l r : Tree) :
    complete p agg s (.join l r) =
    localVote p agg s l.mask r.mask + carry p agg l.mask r.mask * complete p agg s l +
      carry p agg r.mask l.mask * complete p agg s r := by
  unfold complete
  simp only [score, Tree.mask]
  by_cases hs : spec p l.mask r.mask = true
  · have he := spec_colors hs
    have hc := colors_le p (l.mask ||| r.mask)
    simp only [hs, ite_true, carry, spec_swap p l.mask r.mask, localVote, Bool.true_and,
      one_mul, factor]
    rw [show 4 - colors p (l.mask ||| r.mask) + colors p r.mask = 4 - colors p l.mask by omega,
        show 4 - colors p (l.mask ||| r.mask) + colors p l.mask = 4 - colors p r.mask by omega,
        score_scale p agg s l _ (choices p r.mask),
        score_scale p agg s r _ (choices p l.mask)]
    rfl
  · have hs' : spec p r.mask l.mask ≠ true := by simpa only [spec_swap p l.mask r.mask] using hs
    have hr := dup_subtree p agg s r l.mask hs'
    rw [Nat.or_comm] at hr
    rw [ite_eq_right hs, dup_subtree p agg s l r.mask hs, hr]
    simp only [localVote, Bool.eq_false_iff.mpr hs, Bool.false_and, Bool.false_eq_true, ite_false,
      zero_add, complete]

end LocusQuartets.Root
