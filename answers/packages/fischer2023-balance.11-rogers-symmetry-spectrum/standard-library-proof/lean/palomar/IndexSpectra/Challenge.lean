module

public import IndexSpectra.AlgorithmDefs

@[expose] public section

namespace IndexSpectraChallenge
open IndexSpectra

theorem admissible_realized (n k : Nat) (h : Admissible n k) :
    Realizes n k := by
  sorry

theorem rogers_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ rogers t=k) ↔ Admissible n k := by
  sorry

theorem symmetry_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ symmetry t=k) ↔ Admissible n k := by
  sorry

theorem spectra_equal (n : Nat) :
    spectrum rogers n = spectrum symmetry n := by
  sorry

theorem spectrum_card_equal (n : Nat) :
    spectrumCount rogers n = spectrumCount symmetry n := by
  sorry

theorem intermediate_spectrum (index : Tree → Nat)
    (lower : ∀ t, rogers t ≤ index t) (upper : ∀ t, index t ≤ symmetry t)
    (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ index t=k) ↔ Admissible n k := by
  sorry

theorem weight_even (n : Nat) : weight (2*n) = weight n := by
  sorry

theorem weight_odd (n : Nat) : weight (2*n+1) = weight n + 1 := by
  sorry

theorem weight_add_le (a b : Nat) : weight (a+b) ≤ weight a + weight b := by
  sorry

theorem weight_pos (n : Nat) (hn : 0<n) : 0<weight n := by
  sorry

theorem weight_le (n : Nat) : weight n ≤ n := by
  sorry

theorem weight_lt (n : Nat) (hn : 2≤n) : weight n < n := by
  sorry

theorem weight_pow_two (h : Nat) : weight (2^h)=1 := by
  sorry

theorem weight_two_powers (a b : Nat) (hab : a≠b) : weight (2^a+2^b)=2 := by
  sorry

theorem rogers_le_symmetry (t : Tree) : rogers t ≤ symmetry t := by
  sorry

theorem weight_rogers (t : Tree) : weight (leaves t) ≤ rogers t + 1 := by
  sorry

theorem symmetry_upper (t : Tree) : symmetry t ≤ leaves t - 2 := by
  sorry

theorem zero_power (t : Tree) (hz : rogers t=0) : ∃ h : Nat, leaves t=2^h := by
  sorry

theorem zeros_same_shape (a b : Tree) (ha : rogers a=0) (hb : rogers b=0)
    (hn : leaves a=leaves b) : ShapeEq a b := by
  sorry

theorem zero_symmetry (t : Tree) (hz : rogers t=0) : symmetry t=0 := by
  sorry

theorem one_weight_two (t : Tree) (ho : rogers t=1) : weight (leaves t)=2 := by
  sorry

theorem one_symmetry_weight_two (t : Tree) (ho : symmetry t=1) : weight (leaves t)=2 := by
  sorry

theorem rogers_admissible (t : Tree) : Admissible (leaves t) (rogers t) := by
  sorry

theorem symmetry_admissible (t : Tree) : Admissible (leaves t) (symmetry t) := by
  sorry

theorem shape_inflate (a b : Tree) : ShapeEq (inflate a) (inflate b) ↔ ShapeEq a b := by
  sorry

theorem double_fits {t : Tree} {n k : Nat} (h : Fits t n k) :
    Fits (inflate t) (2*n) k := by
  sorry

theorem join_fits {a b : Tree} {n m k j : Nat}
    (ha : Fits a n k) (hb : Fits b m j) (ne : n ≠ m) :
    Fits (.fork a b) (n+m) (k+j+1) := by
  sorry

theorem attach_fits {t : Tree} {n k : Nat} (h : Fits t n k) (hn : 2 ≤ n) :
    Fits (.fork .leaf t) (n+1) (k+1) := by
  sorry

theorem build_correct (n k : Nat) (h : Admissible n k) : Fits (build n k) n k := by
  sorry

theorem witness_iff (n k : Nat) :
    (∃ t, witness n k = some t ∧ Fits t n k) ↔ Admissible n k := by
  sorry

theorem reject_iff (n k : Nat) :
    witness n k = none ↔ ¬ spectrum rogers n k := by
  sorry

theorem prefix_length (n m : Nat) (hn : 2 ≤ n) (hm : m < n) :
    ((List.range m).filter (fun k => decide (Admissible n k))).length =
    m - (weight n - 1) - if 2 ≤ m ∧ weight n = 1 then 1 else 0 := by
  sorry

theorem spectrum_count (index : Tree → Nat)
    (lower : ∀ t, rogers t ≤ index t) (upper : ∀ t, index t ≤ symmetry t)
    (n : Nat) : spectrumCount index n = valueCount n := by
  sorry

end IndexSpectraChallenge
