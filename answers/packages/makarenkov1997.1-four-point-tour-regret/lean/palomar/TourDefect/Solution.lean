module

public import TourDefect.Main
public import TourDefect.Blocks

@[expose] public section

namespace TourDefectChallenge
open TourDefect
variable {X : Type*}

/-- Lemma 1. -/
theorem tour_identity (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X) (p : List X) :
    tour d r p = pathCost (centered d r) p + 2 * (p.map (d r)).sum := by
  exact TourDefect.tour_identity d hd r p

/-- Theorem 2. -/
theorem tour_bound (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X) (eps : ℝ)
    (he : 0 ≤ eps) (hl : RootDefectLE d r eps) (p q : List X) (un : p.Nodup)
    (nr : r ∉ p) (perm : p.Perm q) (greedy : Yushmanov d r p) :
    tour d r p ≤ tour d r q + (p.length - 2 : ℕ) * eps := by
  exact TourDefect.tour_bound d hd r eps he hl p q un nr perm greedy

/-- Lemma 3. -/
theorem quartet_witness (d : Table X) (hd : ∀ i j, d i j = d j i) (r x y z : X) :
    ∃ p q : List X, p.Perm [x,y,z] ∧ p.Perm q ∧ Yushmanov d r p ∧
      tour d r p - tour d r q = d r x + d y z -
        max (d r y + d x z) (d r z + d x y) := by
  exact TourDefect.quartet_witness d hd r x y z

/-- Theorem 4. -/
theorem quartet_calibration (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X)
    (eps : ℝ) (he : 0 ≤ eps) : RootDefectLE d r eps ↔ QuartetBound d r eps := by
  exact TourDefect.quartet_calibration d hd r eps he

/-- Corollary 5. -/
theorem hereditary_iff_four_point (d : Table X) (hd : ∀ i j, d i j = d j i) :
    HereditarilyOptimal d ↔ ∀ r, RootDefectLE d r 0 := by
  exact TourDefect.hereditary_iff_four_point d hd

/-- Proposition 6(a). -/
theorem block_metric (x y z : Label) :
    0 ≤ blockDistance x y ∧ (blockDistance x y = 0 ↔ x = y) ∧
    blockDistance x y = blockDistance y x ∧
    blockDistance x z ≤ blockDistance x y + blockDistance y z ∧
    RootDefectLE blockDistance x 1 := by
  exact TourDefect.block_metric x y z

/-- Proposition 6(b). -/
theorem linear_gap (m : ℕ) :
    (blockOrder m true).length = 3*m ∧ (blockOrder m true).Nodup ∧
    none ∉ blockOrder m true ∧ (blockOrder m true).Perm (blockOrder m false) ∧
    Yushmanov blockDistance none (blockOrder m true) ∧
    tour blockDistance none (blockOrder m true) - tour blockDistance none (blockOrder m false) = m := by
  exact TourDefect.linear_gap m

/-- Proposition 6(c). -/
theorem block_slack_iff (eps : ℝ) : (∀ r, RootDefectLE blockDistance r eps) ↔ 1 ≤ eps := by
  exact TourDefect.block_slack_iff eps

end TourDefectChallenge
