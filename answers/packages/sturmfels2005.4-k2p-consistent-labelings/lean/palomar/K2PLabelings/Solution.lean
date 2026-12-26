import K2PLabelings.Main

open K2PLabelings

namespace K2PLabelingsChallenge

theorem local_iff_image (t : Tree) (x : Raw t) :
    Local t x ↔ ∃ u : LeafInput t, induced t u = x := by
  exact K2PLabelings.local_iff_image t x

theorem realization_at_total (t : Tree) (x : Raw t) (g : State)
    (hx : Local t x) (hg : label g = top t x) :
    ∃ u : LeafInput t, total t u = g ∧ induced t u = x := by
  exact K2PLabelings.realization_at_total t x g hx hg

theorem input_card (t : Tree) : Fintype.card (LeafInput t) = 4 ^ t.leaves := by
  exact K2PLabelings.input_card t

theorem image_size_transfer (t : Tree) :
    imageSize t = (transfer t.leaves).1 + (transfer t.leaves).2 := by
  exact K2PLabelings.image_size_transfer t

theorem image_size_number (t : Tree) : imageSize t = number (t.leaves + 1) := by
  exact K2PLabelings.image_size_number t

theorem shape_independent (t u : Tree) (h : t.leaves = u.leaves) :
    imageSize t = imageSize u := by
  exact K2PLabelings.shape_independent t u h

theorem number_initial : number 1 = 1 ∧ number 2 = 3 := by
  exact K2PLabelings.number_initial

theorem number_recurrence (n : ℕ) :
    number (n + 3) + 2 * number (n + 1) = 4 * number (n + 2) := by
  exact K2PLabelings.number_recurrence n

theorem image_size_closed (t : Tree) :
    4 * (imageSize t : ℝ) =
      (2 + Real.sqrt 2) ^ (t.leaves + 1) +
      (2 - Real.sqrt 2) ^ (t.leaves + 1) := by
  exact K2PLabelings.image_size_closed t

theorem fixed_fibre_count (t : Tree) (x : Raw t) (g : State)
    (hx : Local t x) (hg : label g = top t x) :
    Fintype.card (FixedFibre t x g) = 2 ^ joins t x := by
  exact K2PLabelings.fixed_fibre_count t x g hx hg

theorem fibre_size (t : Tree) (x : Raw t) (hx : Local t x) :
    fibreSize t x = 2 ^ (joins t x + starFlag (top t x)) := by
  exact K2PLabelings.fibre_size t x hx

theorem leaf_stars_balance (t : Tree) (x : Raw t) (hx : Local t x) :
    leafStars t x = 2 * joins t x + starFlag (top t x) := by
  exact K2PLabelings.leaf_stars_balance t x hx

theorem fibre_endpoint_exponent (t : Tree) (x : Raw t) (hx : Local t x) :
    2 * (joins t x + starFlag (top t x)) =
      leafStars t x + starFlag (top t x) := by
  exact K2PLabelings.fibre_endpoint_exponent t x hx

end K2PLabelingsChallenge
