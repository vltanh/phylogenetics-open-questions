import GusfieldAlleleParity.Defs

open GusfieldAlleleParity

namespace GusfieldAlleleParityChallenge

variable {n m : ℕ}

theorem anchor_bit_zero (g : Input n m) (qs : Skeleton g) (p : Column g qs) :
    columnBit g qs p (rootAllele g p.1) = false := by
  sorry

theorem phased_pair (g : Input n m) (x : Phase n m) (i : Fin n) (c : Fin m) :
    let pair := (phasedAllele g x c (some (i, false)), phasedAllele g x c (some (i, true)))
    pair = g.genotype i c ∨ pair = (g.genotype i c).swap := by
  sorry

theorem compatible_laminar (g : Input n m) (qs : Skeleton g) (x : Phase n m) :
    Compatible g qs x ↔ ∀ p q : Column g qs, p ≠ q →
      Disjoint (oneSupport g qs x p) (oneSupport g qs x q) ∨
      oneSupport g qs x p ⊆ oneSupport g qs x q ∨
      oneSupport g qs x q ⊆ oneSupport g qs x p := by
  sorry

theorem fixed_splits_phase_equations (g : Input n m) (qs : Skeleton g) (x : Phase n m) :
    Compatible g qs x ↔ ∃ y, Equations g qs x y := by
  sorry

theorem same_locus_parity (g : Input n m) (qs : Skeleton g) (x : Phase n m)
    (y : Column g qs → Column g qs → Bool) (h : Equations g qs x y)
    (p q : Column g qs) (hpq : p ≠ q) (hsite : p.1 = q.1) (i : Fin n)
    (hi : DoubleHet g qs p q i) :
    y p q = Bool.xor (rawBit g qs i false p) (rawBit g qs i false q) := by
  sorry

theorem choice_bound (g : Input n m) :
    pruferChoiceCount g ≤ (excess g + 2) ^ (excess g) := by
  sorry

end GusfieldAlleleParityChallenge
