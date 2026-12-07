import SparseSDM.Quartets

namespace SparseSDMChallenge

open SparseSDM

theorem two_sums_available {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (matching : M.Matching) :
    ∃ s t : Split, s ≠ t ∧ available M q s ∧ available M q t := by
  exact SparseSDM.two_sums_available M q matching

theorem two_sum_decoding_of_four_point {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (T : BinaryTree n) (D : Distances n) (L η : ℝ) (actual s t : Split)
    (long : 4 * η < L)
    (gap : ∀ u : Split, u ≠ actual → pairSum T.dist q u = pairSum T.dist q actual + 2 * L)
    (close : Within M D η T) (distinct : s ≠ t)
    (leftAvailable : available M q s) (rightAvailable : available M q t) :
    decode D q η s t = actual := by
  exact SparseSDM.two_sum_decoding_of_four_point M q T D L η actual s t long gap close
    distinct leftAvailable rightAvailable

end SparseSDMChallenge
