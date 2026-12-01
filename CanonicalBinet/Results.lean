module
public import CanonicalBinet.Defs
@[expose] public section

namespace CanonicalBinet

/-- Theorem 1, its natural display conclusion for every compatible input. -/
theorem canonical_display (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : Data n → Net n, ∀ B, B.Thin → Compatible B →
      (F B).Valid ∧ (F B).LevelOne ∧ (F B).Displays B ∧
      ∀ p : Equiv.Perm (Fin n), Lift (F B) (F (B.map p)) p := by
  sorry

/-- Theorem 3. All elements of the prescribed subgroup lift precisely when
the subgroup has power-of-two order. -/
theorem binary_symmetries {n : ℕ} (hn : 2 ≤ n) (B : Data n)
    (thin : B.Thin) (compatible : Compatible B) (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : ∀ p ∈ H, preserves B p) :
    (∃ M : Net n, BinaryDisplay B M ∧ ∀ p ∈ H, Lift M M p) ↔
      ∃ a : ℕ, Nat.card H = 2 ^ a := by
  sorry

/-- Corollary 4. The minimum orbit size is the odd part of the group order. -/
theorem least_orbit {n : ℕ} (hn : 2 ≤ n) (B : Data n)
    (thin : B.Thin) (compatible : Compatible B) :
    ∃ d a : ℕ, Odd d ∧ groupSize B = d * 2 ^ a ∧
      (∃ M, BinaryDisplay B M ∧ orbitSize B M = d) ∧
      ∀ M, BinaryDisplay B M → d ∣ orbitSize B M := by
  sorry

end CanonicalBinet
