import SparseSDM.Defs

namespace SparseSDMChallenge

open SparseSDM

/-- Lemma 1, availability of two pair sums. -/
theorem two_sums_available {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (matching : M.Matching) :
    ∃ s t : Split, s ≠ t ∧ available M q s ∧ available M q t := by
  sorry

/-- Lemma 1, any two available sums give the four-point split. -/
theorem two_sum_decoding {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (T : BinaryTree n) (D : Distances n) (e η : ℝ) (s t : Split)
    (nonneg : 0 ≤ η) (long : 4 * η < e) (minimum : T.MinInternal e)
    (close : Within M D η T) (distinct : s ≠ t)
    (leftAvailable : available M q s) (rightAvailable : available M q t) :
    ∀ alternative : Split, alternative ≠ decode D q η s t →
      pairSum T.dist q (decode D q η s t) < pairSum T.dist q alternative := by
  sorry

/-- Theorem 2, the exact mask characterization. -/
theorem identifies_iff_matching {n : ℕ} (hn : 4 ≤ n) (M : Mask n) :
    Identifies M ↔ M.Matching := by
  sorry

/-- Theorem 2, topology recovery under the same error inequality. -/
theorem stable_topology {n : ℕ} (hn : 4 ≤ n) (M : Mask n) (D : Distances n)
    (T U : BinaryTree n) (eT eU η : ℝ) (matching : M.Matching) (nonneg : 0 ≤ η)
    (longT : 4 * η < eT) (longU : 4 * η < eU)
    (minT : T.MinInternal eT) (minU : U.MinInternal eU)
    (closeT : Within M D η T) (closeU : Within M D η U) : T.SameTopology U := by
  sorry

/-- Theorem 3, sharpness for every mask with an omitted pair. -/
theorem sharp_radius {n : ℕ} (hn : 4 ≤ n) (M : Mask n) (e : ℝ)
    (positive : 0 < e) (missing : ∃ a b, a ≠ b ∧ M.has a b = false) :
    ∃ (T U : BinaryTree n) (D : Distances n),
      T.MinInternal e ∧ U.MinInternal e ∧ ¬ T.SameTopology U ∧
      (∀ a b, D a b = D b a) ∧ Within M D (e / 4) T ∧ Within M D (e / 4) U := by
  sorry

end SparseSDMChallenge
