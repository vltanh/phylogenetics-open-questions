import BarcodeDistance.Defs

open scoped BigOperators

namespace BarcodeDistanceChallenge

open BarcodeDistance

variable {n L B : ℕ}

theorem counts_eq (x y : Row L) (sites : List (Fin L)) (s : Stat) :
    raw x y sites s = weighted x y (fun i => sites.count i) s := by
  sorry

theorem count_classes (x y : Row L) (w : Fin L → ℕ) :
    weighted x y w 1 + weighted x y w 2 ≤ weighted x y w 0 := by
  sorry

theorem identical_row_cache (rows : Fin n → Row L) (w : Fin L → ℕ)
    (i j k : Fin n) (h : rows i = rows j) (s : Stat) :
    weighted (rows i) (rows k) w s =
      weighted (rows j) (rows k) w s := by
  sorry

theorem reference_subtable (rows : Fin n → Row L) (query : Row L)
    (w : Fin L → ℕ) (i j : Fin n) (s : Stat) :
    cached rows query w (.inl i) (.inl j) s = weighted (rows i) (rows j) w s := by
  sorry

theorem query_subtable (rows : Fin n → Row L) (query : Row L)
    (w : Fin L → ℕ) (i : Fin n) (s : Stat) :
    cached rows query w (.inl i) (.inr ()) s = weighted (rows i) query w s := by
  sorry

theorem single_cut_identity (e q : Edge n) :
    separate e q = together e q + (if e = q then 2 else 0) := by
  sorry

theorem independent_bits (hB : 0 < B) :
    Function.Injective (block (B := B) (n := n)) := by
  sorry


theorem fixed_width_lower_bound (hB : 0 < B) (width : ℕ)
    (encode : (Fin B → Edge n → Bool) → Fin width → Bool)
    (decode : (Fin width → Bool) → Fin B → Edge n → ℕ)
    (correct : ∀ bits, decode (encode bits) = block bits) :
    B * n.choose 2 ≤ width := by
  sorry

end BarcodeDistanceChallenge
