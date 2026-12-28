import GenotypeLengths.Defs

noncomputable section

open scoped BigOperators

namespace GenotypeLengthsChallenge
open GenotypeLengths

theorem patristic_section (n : ℕ) (h : List Join) (v : Lengths)
    (history : legal h (Finset.range n) n) (e : ℕ) (he : e ∈ lengthIds n h) :
    forcedLengths h (Finset.range n) (patristic n h v) e = v e := by
  sorry

theorem one_edge_lift (n : ℕ) (h : List Join) (d : Matrix) (e f : ℕ) (t : ℝ)
    (sym : validGenotype n d) (history : legal h (Finset.range n) n)
    (he : e ∈ lengthIds n h) (hf : f ∈ lengthIds n h) :
    forcedLengths h (Finset.range n) (shifted d (clade n h e) t) f =
      forcedLengths h (Finset.range n) d f + (if f = e then t else 0) := by
  sorry

theorem exact_lift (n : ℕ) (h : List Join) (d m : Matrix) (v : Lengths)
    (hd : validGenotype n d) (history : legal h (Finset.range n) n) :
    (validGenotype n m ∧ accepts h (Finset.range n) m ∧
      (∀ e ∈ lengthIds n h, forcedLengths h (Finset.range n) m e = v e) ∧
      (∀ i < n, ∀ j < n, residual n h m i j = residual n h d i j)) ↔
    (∀ i < n, ∀ j < n, m i j = (residual n h d + patristic n h v) i j) ∧
      validGenotype n m ∧ accepts h (Finset.range n) m := by
  sorry

theorem permitted_interval (n : ℕ) (h : List Join) (d : Matrix) (e : ℕ) (lo hi : ℝ)
    (hd : validGenotype n d) (history : legal h (Finset.range n) n) :
    Convex ℝ (eligibleOffsets n h d e lo hi) := by
  sorry

theorem cut_slopes (active left : Finset ℕ) (i j : ℕ)
    (hi : i ∈ active) (hj : j ∈ active) (distinct : i ≠ j) :
    q active (cut left) i j =
      if i ∈ left then
        if j ∈ left then -2 * ((active \ left).card : ℝ) else -2
      else
        if j ∈ left then -2 else -2 * ((active ∩ left).card : ℝ) := by
  sorry

theorem pendant_shift (active : Finset ℕ) (c : ℕ → ℝ) (i j : ℕ)
    (hi : i ∈ active) (hj : j ∈ active) (distinct : i ≠ j) :
    q active (pendant c) i j = -2 * (∑ v ∈ active, c v) := by
  sorry

theorem jc_affine (a b : Nucleotide → ℝ) (u : ℝ) :
    (∑ i : Nucleotide, ∑ j : Nucleotide, a i * jc u i j * b j) / 4 =
      intercept a b + slope a b * u := by
  sorry

theorem branch_log_concave {m : ℕ} (a b : Fin m → Nucleotide → ℝ)
    (counts : Fin m → ℕ) (lo hi : ℝ)
    (pos : ∀ u ∈ Set.Icc lo hi, ∀ k : Fin m, 0 < intercept (a k) (b k) + slope (a k) (b k) * u) :
    ConcaveOn ℝ (Set.Icc lo hi) (branchLikelihood a b counts) := by
  sorry

end GenotypeLengthsChallenge
