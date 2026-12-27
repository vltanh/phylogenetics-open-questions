module

public import PathAttachment.StatementSplitting

@[expose] public section

noncomputable section

namespace PathAttachment

def uniformMass (L : ℕ) (j : ℕ) : ℝ :=
  if j < L then 1 / (L : ℝ) else 0

def uniformRun (L : ℕ) (hL : 0 < L) :
    RunSystem 1 (L - 1) (uniformMass L) where
  start := fun _ => 0
  length := fun _ => L
  length_pos := fun _ => hL
  bound := fun _ => Nat.le_of_eq ((Nat.zero_add L).trans (Nat.sub_add_cancel hL).symm)
  separated := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  nonneg := by
    intro j
    unfold uniformMass
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg L)
    · exact le_refl _
  support := by
    intro j
    constructor
    · intro hp
      have hj : j < L := by
        by_contra h
        simp [uniformMass, h] at hp
      exact ⟨0, Nat.zero_le j, by simpa using hj⟩
    · rintro ⟨i, hi0, hi1⟩
      have hj : j < L := by simpa using hi1
      rw [uniformMass, ite_eq_left hj]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr hL)

end PathAttachment
