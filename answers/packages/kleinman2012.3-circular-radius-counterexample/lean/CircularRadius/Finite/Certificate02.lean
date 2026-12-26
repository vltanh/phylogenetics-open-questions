module

public import CircularRadius.Finite.Certificate01

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

private def encodeBits (b : Taxon → Bool) : ℕ :=
  ∑ i : Taxon, if b i then 2 ^ i.val else 0

private theorem bit_encodeBits (b : Taxon → Bool) (i : Taxon) :
    (encodeBits b).testBit i.val = b i := by
  fin_cases i <;>
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    cases h3 : b 3 <;> cases h4 : b 4 <;>
    simp [encodeBits, Fin.sum_univ_succ, h0, h1, h2, h3, h4] <;> decide +kernel

private theorem encodeBits_lt (b : Taxon → Bool) : encodeBits b < 32 := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    cases h3 : b 3 <;> cases h4 : b 4 <;>
    simp [encodeBits, Fin.sum_univ_succ, h0, h1, h2, h3, h4]

private theorem relabelMask_encode (π : Equiv.Perm Taxon) (s : ℕ) :
    relabelMask π s = normalizeMask (encodeBits (fun i => s.testBit (π.symm i).val)) := by
  unfold relabelMask encodeBits
  congr 1
  exact Fintype.sum_equiv π (fun i => if s.testBit i.val then 2 ^ (π i).val else 0)
    (fun j => if s.testBit (π.symm j).val then 2 ^ j.val else 0) (by intro i; simp)

private theorem normalizeMask_lt (s : ℕ) (hs : s < 32) : normalizeMask s < 16 := by
  have h : ∀ s : Fin 32, normalizeMask s.val < 16 := by decide +kernel
  exact h ⟨s, hs⟩

private theorem bit_normalizeMask (s : ℕ) (hs : s < 32) (i : Taxon) :
    (normalizeMask s).testBit i.val = Bool.xor (s.testBit i.val) (s.testBit 4) := by
  have h : ∀ (s : Fin 32) (i : Taxon),
      (normalizeMask s.val).testBit i.val = Bool.xor (s.val.testBit i.val) (s.val.testBit 4) := by
    decide +kernel
  exact h ⟨s, hs⟩ i

private theorem bit_relabelMask (π : Equiv.Perm Taxon) (s : ℕ) (i : Taxon) :
    (relabelMask π s).testBit i.val =
      Bool.xor (s.testBit (π.symm i).val) (s.testBit (π.symm 4).val) := by
  rw [relabelMask_encode, bit_normalizeMask _ (encodeBits_lt _), bit_encodeBits]
  exact congrArg (Bool.xor (s.testBit (π.symm i).val))
    (bit_encodeBits (fun j => s.testBit (π.symm j).val) ⟨4, by decide⟩)

private theorem relabelMask_lt (π : Equiv.Perm Taxon) (s : ℕ) : relabelMask π s < 16 := by
  rw [relabelMask_encode]
  exact normalizeMask_lt _ (encodeBits_lt _)

private theorem bits_injective (s t : ℕ) (hs : s < 16) (ht : t < 16)
    (h : ∀ i : Taxon, s.testBit i.val = t.testBit i.val) : s = t := by
  have faithful : ∀ (s t : Fin 16),
      (∀ i : Taxon, s.val.testBit i.val = t.val.testBit i.val) → s = t := by decide +kernel
  exact congrArg Fin.val (faithful ⟨s, hs⟩ ⟨t, ht⟩ h)

/-- Canonical bit-mask relabelling is a genuine permutation action. -/
theorem relabelMask_comp (π ρ : Equiv.Perm Taxon) (s : ℕ) :
    relabelMask π (relabelMask ρ s) = relabelMask (π * ρ) s := by
  apply bits_injective _ _ (relabelMask_lt _ _) (relabelMask_lt _ _)
  intro i
  simp only [bit_relabelMask]
  change ((s.testBit (ρ.symm (π.symm i)).val ^^ s.testBit (ρ.symm 4).val) ^^
    (s.testBit (ρ.symm (π.symm 4)).val ^^ s.testBit (ρ.symm 4).val)) =
      (s.testBit (ρ.symm (π.symm i)).val ^^ s.testBit (ρ.symm (π.symm 4)).val)
  cases s.testBit (ρ.symm (π.symm i)).val <;>
    cases s.testBit (ρ.symm (π.symm 4)).val <;> cases s.testBit (ρ.symm 4).val <;> rfl

theorem relabelSystem_comp (π ρ : Equiv.Perm Taxon) (s : Finset ℕ) :
    relabelSystem π (relabelSystem ρ s) = relabelSystem (π * ρ) s := by
  simp only [relabelSystem, Finset.image_image, Function.comp_def, relabelMask_comp]

end CircularRadius
