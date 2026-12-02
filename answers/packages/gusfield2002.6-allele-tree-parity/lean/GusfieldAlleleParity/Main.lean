import GusfieldAlleleParity.Defs

open GusfieldAlleleParity

namespace GusfieldAlleleParityChallenge

variable {n m : ℕ}

theorem anchor_bit_zero (g : Input n m) (qs : Skeleton g) (p : Column g qs) :
    columnBit g qs p (rootAllele g p.1) = false := by
  sorry

theorem allele_tree_split_characterization (g : Input n m) (x : Phase n m)
    (hn : 0 < n) :
    Nonempty (AnchorTree g x) ↔ ∃ qs : Skeleton g, Compatible g qs x := by
  sorry

theorem fixed_splits_phase_equations (g : Input n m) (qs : Skeleton g) (x : Phase n m) :
    Compatible g qs x ↔ ∃ y, Equations g qs x y := by
  sorry

theorem complete_search_certificate (g : Input n m) (hn : 0 < n) :
    Solvable g ↔ ∃ qs : Skeleton g, ∃ x y, Equations g qs x y := by
  sorry

theorem labelled_tree_choice_count (g : Input n m) :
    Nat.card (Skeleton g) = pruferChoiceCount g := by
  sorry

theorem choice_bound (g : Input n m) :
    pruferChoiceCount g ≤ (excess g + 2) ^ (excess g) := by
  sorry

theorem homozygous_reduction (h : Fin n → Fin m → ℕ) (chosen : Fin n) :
    Nonempty (PhasedWitness h) ↔ Solvable (homozygousInput h chosen) := by
  sorry

end GusfieldAlleleParityChallenge
