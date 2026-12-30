module

public import LocusQuartets.RootModel
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace LocusQuartets.Kingman

open Root

/-- Cycle the colors assigned to the ordinary root lineages. The first
color and all hidden paralogy witnesses retain their assignments. -/
def cycle (p : Pattern) : Pattern := ⟨p.x, p.z, p.w, p.y, p.hidden⟩

def cycleSplit : Split → Split
  | .xy => .xw
  | .xz => .xy
  | .xw => .xz

theorem cycle_colors (p : Pattern) (m : ℕ) : colors (cycle p) m = colors p m := by
  simp only [colors, cycle]
  omega

theorem cycle_choices (p : Pattern) (m : ℕ) : choices (cycle p) m = choices p m := by
  simp only [choices, cycle]
  ring

theorem cycle_spec (p : Pattern) (a b : ℕ) : spec (cycle p) a b = spec p a b := by
  simp only [spec, cycle_colors]
  rfl

private theorem cycle_pairing (p : Pattern) (m : ℕ) (h : colors p m = 2) :
    pairing (cycle p) m = cycleSplit (pairing p m) := by
  by_cases hx : m &&& p.x = 0 <;> by_cases hy : m &&& p.y = 0 <;>
    by_cases hz : m &&& p.z = 0 <;> by_cases hw : m &&& p.w = 0 <;>
    simp [cycle, colors, pairing, present, hx, hy, hz, hw, cycleSplit] at h ⊢

private theorem cycle_match (a b : Split) :
    (cycleSplit a == cycleSplit b) = (a == b) := by
  cases a <;> cases b <;> rfl

theorem cycle_accepts (p : Pattern) (s : Split) (a b e : ℕ) :
    accepts (cycle p) (cycleSplit s) a b e = accepts p s a b e := by
  have no {x : ℕ} (h : x ≠ 2) : (x == 2) = false := Bool.eq_false_iff.mpr fun q => h (beq_iff_eq.mp q)
  simp only [accepts, cycle_colors]
  by_cases ha : colors p a = 2
  · rw [cycle_pairing p a ha, cycle_match]
    by_cases hb : colors p b = 2
    · rw [cycle_pairing p b hb, cycle_match]
    · simp [no hb]
  · by_cases hb : colors p b = 2
    · rw [cycle_pairing p b hb, cycle_match]
      simp [no ha]
    · simp [no ha, no hb]

/-- Cycling ordinary labels permutes the votes on each genealogy, including
the exclusion count and the count by anchor classes. -/
theorem cycle_score (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    score (cycle p) agg (cycleSplit s) t e w = score p agg s t e w := by
  induction t generalizing e w with
  | leaf i => rfl
  | join l r hl hr =>
    simp only [score, cycle_spec, cycle_accepts, cycle_colors, cycle_choices, hl, hr]

theorem cycle_contrast (p : Pattern) (agg : Bool) (t : Tree) (e w : ℕ) :
    let gap := fun q => (score q agg .xy t e w : ℤ) - score q agg .xz t e w
    gap p + gap (cycle p) + gap (cycle (cycle p)) = 0 := by
  have h₁ (q : Pattern) : score (cycle q) agg .xy t e w = score q agg .xz t e w :=
    cycle_score q agg .xz t e w
  have h₂ (q : Pattern) : score (cycle q) agg .xz t e w = score q agg .xw t e w :=
    cycle_score q agg .xw t e w
  have h₃ (q : Pattern) : score (cycle q) agg .xw t e w = score q agg .xy t e w :=
    cycle_score q agg .xy t e w
  simp only [h₁, h₂, h₃]
  ring

end LocusQuartets.Kingman
