module

public import IndexSpectra.Main

@[expose] public section

namespace IndexSpectra

theorem witness_iff (n k : Nat) :
    (∃ t, witness n k = some t ∧ Fits t n k) ↔ Admissible n k := by
  by_cases h : Admissible n k
  · exact ⟨fun _ => h, fun _ => ⟨build n k, by simp [witness,h], build_correct n k h⟩⟩
  · simp [witness,h]

theorem reject_iff (n k : Nat) :
    witness n k = none ↔ ¬ spectrum rogers n k := by
  unfold spectrum
  rw [rogers_spectrum]
  by_cases h : Admissible n k <;> simp [witness,h]

theorem prefix_length (n m : Nat) (hn : 2 ≤ n) (hm : m < n) :
    ((List.range m).filter (fun k => decide (Admissible n k))).length =
    m - (weight n - 1) - if 2 ≤ m ∧ weight n = 1 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (by omega)
    rw [List.range_succ, List.filter_append, List.length_append,h]
    have hw := weight_pos n (by omega)
    by_cases hk : Admissible n m
    · simp only [List.filter_cons, decide_eq_true hk, List.filter_nil, List.length_cons,
        List.length_nil, ↓reduceIte]
      unfold Admissible at hk
      split <;> split <;> omega
    · simp only [List.filter_cons, decide_eq_false hk, List.filter_nil, List.length_nil,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      unfold Admissible at hk
      split <;> split <;> omega

theorem spectrum_count (index : Tree → Nat)
    (lower : ∀ t, rogers t ≤ index t) (upper : ∀ t, index t ≤ symmetry t)
    (n : Nat) : spectrumCount index n = valueCount n := by
  have test : (fun k => @decide (spectrum index n k) (Classical.propDecidable _)) =
      (fun k => decide (Admissible n k)) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact intermediate_spectrum index lower upper n k
  unfold spectrumCount
  rw [test]
  match n with
  | 0 => simp [valueCount]
  | 1 => decide +kernel
  | m+2 =>
    have h := prefix_length (m+2) (m+1) (by omega) (by omega)
    have hw := weight_pos (m+2) (by omega)
    have hb := weight_lt (m+2) (by omega)
    have hn : ¬ Admissible (m+2) (m+1) := by unfold Admissible; omega
    rw [List.range_succ, List.filter_append, List.length_append, h, valueCount]
    simp only [List.filter_cons, decide_eq_false hn, List.filter_nil, List.length_nil,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases he : m=1
    · subst m
      decide +kernel
    rw [ite_eq_right (show m + 2 ≠ 1 by omega)]
    split <;> split <;> omega

end IndexSpectra
