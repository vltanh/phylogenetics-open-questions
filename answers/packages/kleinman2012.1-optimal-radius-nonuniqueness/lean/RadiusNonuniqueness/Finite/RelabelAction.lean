import RadiusNonuniqueness.Defs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

private def encodeBits (b : Taxon → Bool) : ℕ :=
  ∑ i : Taxon, if b i then 2 ^ i.val else 0

private theorem bit_encodeBits (b : Taxon → Bool) (i : Taxon) :
    bit (encodeBits b) i = b i := by
  fin_cases i <;>
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    cases h3 : b 3 <;> cases h4 : b 4 <;> cases h5 : b 5 <;>
    simp [encodeBits, bit, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5] <;> decide +kernel

private theorem encodeBits_lt (b : Taxon → Bool) : encodeBits b < 64 := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    cases h3 : b 3 <;> cases h4 : b 4 <;> cases h5 : b 5 <;>
    simp [encodeBits, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5]

private theorem relabelMask_encode (π : Equiv.Perm Taxon) (s : ℕ) :
    relabelMask π s = encodeBits (fun i => bit s (π.symm i)) := by
  unfold relabelMask encodeBits
  exact Fintype.sum_equiv π (fun i => if bit s i then 2 ^ (π i).val else 0)
    (fun j => if bit s (π.symm j) then 2 ^ j.val else 0) (by intro i; simp)

private theorem bit_relabelMask (π : Equiv.Perm Taxon) (s : ℕ) (i : Taxon) :
    bit (relabelMask π s) i = bit s (π.symm i) := by
  rw [relabelMask_encode, bit_encodeBits]

private theorem relabelMask_lt (π : Equiv.Perm Taxon) (s : ℕ) :
    relabelMask π s < 64 := by
  rw [relabelMask_encode]
  exact encodeBits_lt _

private theorem normal_lt (s : ℕ) (hs : s < 64) : normal 63 s < 32 := by
  have h : ∀ s : Fin 64, normal 63 s.val < 32 := by decide +kernel
  exact h ⟨s, hs⟩

private theorem bit_normal (s : ℕ) (hs : s < 64) (i : Taxon) :
    bit (normal 63 s) i = Bool.xor (bit s i) (bit s 5) := by
  have h : ∀ (s : Fin 64) (i : Taxon),
      bit (normal 63 s.val) i = Bool.xor (bit s.val i) (bit s.val 5) := by decide +kernel
  exact h ⟨s, hs⟩ i

private theorem bits_injective (s t : ℕ) (hs : s < 64) (ht : t < 64)
    (h : ∀ i : Taxon, bit s i = bit t i) : s = t := by
  have faithful : ∀ (s t : Fin 64), (∀ i : Taxon, bit s.val i = bit t.val i) → s = t := by
    decide +kernel
  exact congrArg Fin.val (faithful ⟨s, hs⟩ ⟨t, ht⟩ h)

private theorem normal_relabel_comp (π ρ : Equiv.Perm Taxon) (s : ℕ) :
    normal 63 (relabelMask π (normal 63 (relabelMask ρ s))) =
      normal 63 (relabelMask (π * ρ) s) := by
  have hleft := normal_lt (relabelMask π (normal 63 (relabelMask ρ s)))
    (relabelMask_lt π (normal 63 (relabelMask ρ s)))
  have hright := normal_lt (relabelMask (π * ρ) s) (relabelMask_lt (π * ρ) s)
  apply bits_injective _ _ (by omega) (by omega)
  intro i
  simp only [bit_normal _ (relabelMask_lt _ _), bit_relabelMask]
  change ((bit s (ρ.symm (π.symm i)) ^^ bit s (ρ.symm 5)) ^^
    (bit s (ρ.symm (π.symm 5)) ^^ bit s (ρ.symm 5))) =
    (bit s (ρ.symm (π.symm i)) ^^ bit s (ρ.symm (π.symm 5)))
  cases bit s (ρ.symm (π.symm i)) <;> cases bit s (ρ.symm (π.symm 5)) <;>
    cases bit s (ρ.symm 5) <;> rfl

theorem relabelTopology_comp (π ρ : Equiv.Perm Taxon) (t : Topology) :
    relabelTopology π (relabelTopology ρ t) = relabelTopology (π * ρ) t := by
  simp only [relabelTopology, Finset.image_image, Function.comp_def, normal_relabel_comp]

end RadiusNonuniqueness
