module
public import CanonicalBinet.Results
@[expose] public section

namespace CanonicalBinetChallenge
open CanonicalBinet

/-- Theorem 1, its natural display conclusion for every compatible input. -/
theorem canonical_display (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : Data n → Net n, ∀ B, B.Thin → Compatible B →
      (F B).Valid ∧ (F B).LevelOne ∧ (F B).Displays B ∧
      ∀ p : Equiv.Perm (Fin n), Lift (F B) (F (B.map p)) p := by
  exact CanonicalBinet.canonical_display n hn

/-- Theorem 3. All elements of the prescribed subgroup lift precisely when
the subgroup has power-of-two order. -/
theorem binary_symmetries {n : ℕ} (hn : 2 ≤ n) (B : Data n)
    (thin : B.Thin) (compatible : Compatible B) (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : ∀ p ∈ H, preserves B p) :
    (∃ M : Net n, BinaryDisplay B M ∧ ∀ p ∈ H, Lift M M p) ↔
      ∃ a : ℕ, Nat.card H = 2 ^ a := by
  exact CanonicalBinet.binary_symmetries hn B thin compatible H hH

/-- Corollary 4. The minimum orbit size is the odd part of the group order. -/
theorem least_orbit {n : ℕ} (hn : 2 ≤ n) (B : Data n)
    (thin : B.Thin) (compatible : Compatible B) :
    ∃ d a : ℕ, Odd d ∧ groupSize B = d * 2 ^ a ∧
      (∃ M, BinaryDisplay B M ∧ orbitSize B M = d) ∧
      ∀ M, BinaryDisplay B M → d ∣ orbitSize B M := by
  exact CanonicalBinet.least_orbit hn B thin compatible

end CanonicalBinetChallenge
