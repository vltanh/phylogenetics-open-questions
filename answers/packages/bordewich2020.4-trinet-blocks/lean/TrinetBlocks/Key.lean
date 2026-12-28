module
public import TrinetBlocks.Defs

@[expose] public noncomputable section
namespace TrinetBlocks

private theorem sortedPair_comm (a b : Nat) : sortedPair a b = sortedPair b a := by
  simp [sortedPair, min_comm, max_comm]

theorem sortedPair_eq {a b c d : Nat} :
    sortedPair a b = sortedPair c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro h
    have h := Nat.pair_eq_pair.mp h
    by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at h
      exact Or.inl h
    · have hd : d ≤ c := by omega
      simp only [min_eq_left hab, max_eq_right hab, min_eq_right hd, max_eq_left hd] at h
      exact Or.inr h
    · have hb : b ≤ a := by omega
      simp only [min_eq_right hb, max_eq_left hb, min_eq_left hcd, max_eq_right hcd] at h
      exact Or.inr ⟨h.2,h.1⟩
    · have hb : b ≤ a := by omega
      have hd : d ≤ c := by omega
      simp only [min_eq_right hb, max_eq_left hb, min_eq_right hd, max_eq_left hd] at h
      exact Or.inl ⟨h.2,h.1⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact sortedPair_comm _ _

mutual

theorem key_eq_codeIso (a b : Tree) : key a = key b ↔ CodeIso a b := by
  cases a <;> cases b <;>
    simp [key, CodeIso, Nat.add_left_cancel_iff, Nat.pair_eq_pair, sortedPair_eq,
      Nat.add_eq_zero_iff] <;>
    first
    | rfl
    | omega
    | simp only [key_eq_codeIso, keyF_eq_sideIso]

theorem keyF_eq_sideIso (a b : Forest) : keyF a = keyF b ↔ SideIso a b := by
  cases a <;> cases b <;>
    simp [keyF, SideIso, Nat.add_left_cancel_iff, Nat.pair_eq_pair, Nat.add_eq_zero_iff] <;>
    first
    | rfl
    | omega
    | simp only [key_eq_codeIso, keyF_eq_sideIso]

end

end TrinetBlocks
