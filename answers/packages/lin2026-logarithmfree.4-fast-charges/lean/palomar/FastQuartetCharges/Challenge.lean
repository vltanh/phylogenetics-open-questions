module

public import FastQuartetCharges.Defs

set_option warningAsError false

public noncomputable section

open scoped BigOperators
namespace FastQuartetCharges

attribute [local instance] Classical.propDecidable

theorem charge_polynomial (a b c d : Side) : polynomial a b c d = charged a b c d := by
  sorry

theorem one_side_subtree_sum {α β : Type*} [DecidableEq α]
    (a b : Finset α) (t : α) (B : Finset β) (w : α → β → ℤ)
    (hd : Disjoint a b) (hta : t ∉ a) (htb : t ∉ b) :
    rectangle (insert t (a ∪ b)) B w =
      rectangle a B w + rectangle b B w + rectangle {t} B w := by
  sorry

theorem coefficient_directory_bound {t : ℕ} (length : Fin t → ℕ) (s : ℕ) :
    Nat.factorial s * (∑ I ∈ (Finset.univ : Finset (Fin t)).powersetCard s,
      ∏ i ∈ I, 6 * length i) ≤ (6 * ∑ i, length i) ^ s := by
  sorry

theorem ordered_transition_count {t : ℕ} (n : Fin t → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Fintype.card {f : (i : Fin t) → Choice (n i) // Valid f} +
      2 * (∏ i, 2 * n i) = (∏ i, (6 * n i - 3)) + 1 := by
  sorry

theorem canonical_halves_transitions {t : ℕ} (n : Fin t → ℕ) :
    2 * Fintype.card {f : (i : Fin t) → Choice (n i) // Valid f ∧ Canonical f} =
      Fintype.card {f : (i : Fin t) → Choice (n i) // Valid f} := by
  sorry

theorem coefficient_change_preserves_partition {U V : Type*} [AddGroup V]
    (base : U → V) (shift : V) (a b : U) :
    base a + shift = base b + shift ↔ base a = base b := by
  sorry

end FastQuartetCharges
