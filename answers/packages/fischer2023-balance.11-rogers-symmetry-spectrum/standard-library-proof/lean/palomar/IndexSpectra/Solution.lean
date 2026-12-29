module

public import IndexSpectra.Count

@[expose] public section

namespace IndexSpectraChallenge
open IndexSpectra

theorem admissible_realized (n k : Nat) (h : Admissible n k) :
    Realizes n k := by
  exact IndexSpectra.admissible_realized n k h

theorem rogers_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ rogers t=k) ↔ Admissible n k := by
  exact IndexSpectra.rogers_spectrum n k

theorem symmetry_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ symmetry t=k) ↔ Admissible n k := by
  exact IndexSpectra.symmetry_spectrum n k

theorem spectra_equal (n : Nat) :
    spectrum rogers n = spectrum symmetry n := by
  exact IndexSpectra.spectra_equal n

theorem spectrum_card_equal (n : Nat) :
    spectrumCount rogers n = spectrumCount symmetry n := by
  exact IndexSpectra.spectrum_card_equal n

theorem intermediate_spectrum (index : Tree → Nat)
    (lower : ∀ t, rogers t ≤ index t) (upper : ∀ t, index t ≤ symmetry t)
    (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ index t=k) ↔ Admissible n k := by
  exact IndexSpectra.intermediate_spectrum index lower upper n k

theorem weight_even (n : Nat) : weight (2*n) = weight n := by
  exact IndexSpectra.weight_even n

theorem weight_odd (n : Nat) : weight (2*n+1) = weight n + 1 := by
  exact IndexSpectra.weight_odd n

theorem weight_add_le (a b : Nat) : weight (a+b) ≤ weight a + weight b := by
  exact IndexSpectra.weight_add_le a b

theorem weight_pos (n : Nat) (hn : 0<n) : 0<weight n := by
  exact IndexSpectra.weight_pos n hn

theorem weight_le (n : Nat) : weight n ≤ n := by
  exact IndexSpectra.weight_le n

theorem weight_lt (n : Nat) (hn : 2≤n) : weight n < n := by
  exact IndexSpectra.weight_lt n hn

theorem weight_pow_two (h : Nat) : weight (2^h)=1 := by
  exact IndexSpectra.weight_pow_two h

theorem weight_two_powers (a b : Nat) (hab : a≠b) : weight (2^a+2^b)=2 := by
  exact IndexSpectra.weight_two_powers a b hab

theorem rogers_le_symmetry (t : Tree) : rogers t ≤ symmetry t := by
  exact IndexSpectra.rogers_le_symmetry t

theorem weight_rogers (t : Tree) : weight (leaves t) ≤ rogers t + 1 := by
  exact IndexSpectra.weight_rogers t

theorem symmetry_upper (t : Tree) : symmetry t ≤ leaves t - 2 := by
  exact IndexSpectra.symmetry_upper t

theorem zero_power (t : Tree) (hz : rogers t=0) : ∃ h : Nat, leaves t=2^h := by
  exact IndexSpectra.zero_power t hz

theorem zeros_same_shape (a b : Tree) (ha : rogers a=0) (hb : rogers b=0)
    (hn : leaves a=leaves b) : ShapeEq a b := by
  exact IndexSpectra.zeros_same_shape a b ha hb hn

theorem zero_symmetry (t : Tree) (hz : rogers t=0) : symmetry t=0 := by
  exact IndexSpectra.zero_symmetry t hz

theorem one_weight_two (t : Tree) (ho : rogers t=1) : weight (leaves t)=2 := by
  exact IndexSpectra.one_weight_two t ho

theorem one_symmetry_weight_two (t : Tree) (ho : symmetry t=1) : weight (leaves t)=2 := by
  exact IndexSpectra.one_symmetry_weight_two t ho

theorem rogers_admissible (t : Tree) : Admissible (leaves t) (rogers t) := by
  exact IndexSpectra.rogers_admissible t

theorem symmetry_admissible (t : Tree) : Admissible (leaves t) (symmetry t) := by
  exact IndexSpectra.symmetry_admissible t

theorem shape_inflate (a b : Tree) : ShapeEq (inflate a) (inflate b) ↔ ShapeEq a b := by
  exact IndexSpectra.shape_inflate a b

theorem double_fits {t : Tree} {n k : Nat} (h : Fits t n k) :
    Fits (inflate t) (2*n) k := by
  exact IndexSpectra.double_fits h

theorem join_fits {a b : Tree} {n m k j : Nat}
    (ha : Fits a n k) (hb : Fits b m j) (ne : n ≠ m) :
    Fits (.fork a b) (n+m) (k+j+1) := by
  exact IndexSpectra.join_fits ha hb ne

theorem attach_fits {t : Tree} {n k : Nat} (h : Fits t n k) (hn : 2 ≤ n) :
    Fits (.fork .leaf t) (n+1) (k+1) := by
  exact IndexSpectra.attach_fits h hn

theorem build_correct (n k : Nat) (h : Admissible n k) : Fits (build n k) n k := by
  exact IndexSpectra.build_correct n k h

theorem witness_iff (n k : Nat) :
    (∃ t, witness n k = some t ∧ Fits t n k) ↔ Admissible n k := by
  exact IndexSpectra.witness_iff n k

theorem reject_iff (n k : Nat) :
    witness n k = none ↔ ¬ spectrum rogers n k := by
  exact IndexSpectra.reject_iff n k

theorem prefix_length (n m : Nat) (hn : 2 ≤ n) (hm : m < n) :
    ((List.range m).filter (fun k => decide (Admissible n k))).length =
    m - (weight n - 1) - if 2 ≤ m ∧ weight n = 1 then 1 else 0 := by
  exact IndexSpectra.prefix_length n m hn hm

theorem spectrum_count (index : Tree → Nat)
    (lower : ∀ t, rogers t ≤ index t) (upper : ∀ t, index t ≤ symmetry t)
    (n : Nat) : spectrumCount index n = valueCount n := by
  exact IndexSpectra.spectrum_count index lower upper n

end IndexSpectraChallenge
