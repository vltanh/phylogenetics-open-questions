module

public import MaximumWidth.Classification

@[expose] public section
namespace MaximumWidth

/-- Two ordered presentations of the same unlabelled binary shape. -/
inductive SameShape : Binary → Binary → Prop where
  | leaf : SameShape .leaf .leaf
  | aligned {a b c d : Binary} : SameShape a c → SameShape b d →
      SameShape (.fork a b) (.fork c d)
  | reversed {a b c d : Binary} : SameShape a d → SameShape b c →
      SameShape (.fork a b) (.fork c d)

theorem shape_invariance {a b : Binary} (same : SameShape a b) :
    leaves a=leaves b ∧ ∀ h : ℕ, width a h=width b h := by
  induction same with
  | leaf => exact ⟨rfl,fun _=>rfl⟩
  | aligned _ _ ia ib =>
    refine ⟨by simp [leaves,ia.1,ib.1],?_⟩
    intro h
    cases h <;> simp [width,ia.2,ib.2]
  | reversed _ _ ia ib =>
    refine ⟨by simp [leaves,ia.1,ib.1,Nat.add_comm],?_⟩
    intro h
    cases h <;> simp [width,ia.2,ib.2,Nat.add_comm]

theorem peak_invariant {a b : Binary} (same : SameShape a b) : peak a=peak b := by
  have eq := (shape_invariance same).2
  apply le_antisymm
  · apply (peak_le_iff _ _).mpr
    intro h
    rw [eq h]
    exact width_le_peak _ _
  · apply (peak_le_iff _ _).mpr
    intro h
    rw [← eq h]
    exact width_le_peak _ _

theorem example_maxima : maximum 12=10 ∧ maximum 13=12 := by decide +kernel

end MaximumWidth
