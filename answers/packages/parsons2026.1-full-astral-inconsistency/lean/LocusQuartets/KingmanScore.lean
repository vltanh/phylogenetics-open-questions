module

public import LocusQuartets.KingmanProjection
public import LocusQuartets.RootAnchor
public import LocusQuartets.RootKingman

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

private theorem present_union (a b s : ℕ) :
    present (a ||| b) s ≤ 1 ∧ present (a ||| b) s ≤ present a s + present b s := by
  simp only [present, Nat.and_or_distrib_right, beq_iff_eq, Nat.or_eq_zero_iff]
  by_cases ha : a &&& s = 0 <;> by_cases hb : b &&& s = 0 <;> simp [ha,hb]

theorem spec_pairing {p : Pattern} {a b : ℕ} (h : spec p a b = true)
    (ha : colors p a = 2) (hb : colors p b = 2) : pairing p a = pairing p b := by
  have hu := spec_colors h
  unfold colors at ha hb hu
  have hx := present_union a b p.x
  have hy := present_union a b p.y
  have hz := present_union a b p.z
  have hw := present_union a b p.w
  simp only [pairing, beq_iff_eq]
  simp only [show present a p.x = present a p.y ↔ present b p.x = present b p.y by omega,
    show present a p.x = present a p.z ↔ present b p.x = present b p.z by omega]

theorem spec_accepts_swap {p : Pattern} {a b : ℕ} (h : spec p a b = true)
    (s : Split) (e : ℕ) : accepts p s a b e = accepts p s b a e := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  by_cases ha : colors p a = 2 <;> by_cases hb : colors p b = 2
  · simp [ha,hb,spec_pairing h ha hb]
  · simp [ha,hb, and_assoc]
  · simp [ha,hb, and_assoc]
  · simp [ha,hb]

theorem score_swap (p : Pattern) (agg : Bool) (s : Split) (l r : Tree) (e w : ℕ) :
    score p agg s (.join l r) e w = score p agg s (.join r l) e w := by
  simp only [score, spec_swap p l.mask r.mask]
  split
  next h =>
    rw [spec_accepts_swap h s e, Nat.mul_right_comm w (choices p l.mask)]
    ac_rfl
  exact Nat.add_comm _ _

theorem score_orient (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    score p agg s (orient t) e w = score p agg s t e w := by
  induction t generalizing e w with
  | leaf => rfl
  | join l r hl hr =>
    rw [orient, orderedJoin]
    split
    · simp only [score, orient_mask, hl, hr]
    · rw [score_swap]
      simp only [score, orient_mask, hl, hr]

theorem score_project {p : Pattern} {b : ℕ} (h : Supports p b)
    (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    scoreOf p agg s (project b t) e w = score p agg s t e w := by
  rw [← score_prune h agg s t, project]
  cases prune b t <;> simp [scoreOf, score_orient]

/-- Evaluate a root tree using one vote per anchor or every admissible copy. -/
def scoreTest (p : Pattern) (agg : Bool) (s : Split) (t : Tree) : ℝ :=
  score p agg s t 0 1

theorem lift_scoreTest {p : Pattern} {b : ℕ} (h : Supports p b)
    (agg : Bool) (s : Split) :
    lifted b (scoreTest p agg s) = scoreTest p agg s := by
  funext t
  have he := score_project h agg s t 0 1
  cases hp : project b t <;> simp [lifted, hp, scoreTest, scoreOf] at he ⊢ <;>
    exact_mod_cast he

theorem ranked_votes (p : Pattern) (agg : Bool) (s : Split) (m : ℕ) (hm : 0 < m) :
    ranked (forestTest (scoreTest p agg s) (initial m)) (size m) [] =
      (votes p agg s m : ℝ) / count m := by
  rw [ranked_initial, pairEval_initial _ m hm]
  simp only [votes, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul, scoreTest]

/-- Extra root lineages that carry no focal mark or paralogy witness
leave each expected quartet score unchanged. -/
theorem ranked_score_projection {p : Pattern} {b : ℕ} (h : Supports p b)
    (agg : Bool) (s : Split) (m : ℕ) :
    ranked (forestTest (scoreTest p agg s) (initial m)) (size m) [] =
      ranked (forestTest (scoreTest p agg s) (initial (m &&& b))) (size (m &&& b)) [] := by
  simpa only [lift_scoreTest h] using ranked_projection (scoreTest p agg s) b m

theorem votes_projection {p : Pattern} {b : ℕ} (h : Supports p b)
    (agg : Bool) (s : Split) (m : ℕ) (hm : 0 < m) (hb : 0 < m &&& b) :
    (votes p agg s m : ℝ) / count m =
      (votes p agg s (m &&& b) : ℝ) / count (m &&& b) := by
  rw [← ranked_votes p agg s m hm, ← ranked_votes p agg s (m &&& b) hb,
    ranked_score_projection h]

theorem ranked_doubles {m : ℕ} {p q : Bool} (h : m &&& 255 = mask p q)
    (agg : Bool) (s : Split) :
    ranked (forestTest (scoreTest doubles agg s) (initial m)) (size m) [] = mean agg p q s := by
  rw [ranked_score_projection doubles_support, h, ranked_votes _ _ _ _ (by cases p <;> cases q <;> decide)]
  rfl

theorem ranked_central {m : ℕ} {extra : Bool} (h : m &&& 63 = centralMask extra)
    (agg : Bool) (s : Split) :
    ranked (forestTest (scoreTest central agg s) (initial m)) (size m) [] = centralMean agg extra s := by
  rw [ranked_score_projection central_support, h, ranked_votes _ _ _ _ (by cases extra <;> decide)]
  rfl

end LocusQuartets.Kingman
