module

public import SackinOrbits.Defs

public noncomputable section
namespace SackinOrbitsChallenge
open SackinOrbits

theorem code_iff_iso (a b : Tree) : a.code = b.code ↔ Iso a b := by
  sorry

theorem sackin_lower_bound (t : Tree) (h : ℕ) :
    (h+2)*t.leaves ≤ t.sackin + 2^(h+1) := by
  sorry

theorem sackin_equality_iff (t : Tree) (h : ℕ) :
    t.sackin + 2^(h+1) = (h+2)*t.leaves ↔ AtLevels h t := by
  sorry

theorem at_levels_exists (h k : ℕ) (hk : k ≤ 2^h) :
    ∃ t : Tree, t.leaves = 2^h + k ∧ AtLevels h t := by
  sorry

theorem minimum_iff_at_levels (h : ℕ) (t : Tree)
    (lower : 2^h ≤ t.leaves) (upper : t.leaves ≤ 2^(h+1)) :
    (∀ u : Tree, u.leaves = t.leaves → t.sackin ≤ u.sackin) ↔ AtLevels h t := by
  sorry

theorem minimum_codes_profile (n : ℕ) (hn : 0 < n) :
    minCodes n = {c | ∃ t : Tree, t.code = c ∧ t.leaves = n ∧ AtLevels n.log2 t} := by
  sorry

theorem complement (h j : ℕ) (hj : j ≤ 2^h) :
    orbitCount h j = orbitCount h (2^h-j) := by
  sorry

theorem orbit_empty (h : ℕ) : orbitCount h 0 = 1 := by
  sorry

theorem power_of_two_minimizer (h : ℕ) :
    minCodes (2^h) = {(Tree.perfect h).code} := by
  sorry

theorem word_branching_triple {h : ℕ} {x y z : Word h}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    binaryTriple (prefixLength x y) (prefixLength x z) (prefixLength y z) := by
  sorry

theorem newton_difference (j r : ℕ) (hj : 0 < j) (hr : r < j)
    (expansion : ∀ h, orbitCount h j = closed h j) :
    (coefficient j r : ℤ) = ∑ i ∈ Finset.range (r+1),
      (-1 : ℤ)^(r-i) * (Nat.choose r i : ℤ) * (orbitCount i j : ℤ) := by
  sorry

theorem marked_tree_profile (h : ℕ) (marks : Finset (Word h)) :
    (markedTree h marks).leaves = 2^h + marks.card ∧ AtLevels h (markedTree h marks) := by
  sorry

theorem marked_tree_surjective {h : ℕ} {t : Tree} (ht : AtLevels h t) :
    ∃ marks, markedTree h marks = t := by
  sorry

theorem minimum_codes_marked (n : ℕ) (hn : 0 < n) :
    minCodes n = {c | ∃ marks : Finset (Word n.log2),
      marks.card = n - 2^n.log2 ∧ (markedTree n.log2 marks).code = c} := by
  sorry

end SackinOrbitsChallenge
