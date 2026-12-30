module

public import LocusQuartets.KingmanExchange

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

/-- Two lineage sets agree outside the designated ordinary slots. -/
def AgreeOff (i j k a b : ℕ) : Prop :=
  ∀ t, t ≠ i → t ≠ j → t ≠ k → (t ∈ lineages a ↔ t ∈ lineages b)

/-- Three of the marks have single, distinct carriers. These carriers
neither carry the fourth mark nor participate in hidden conflicts. -/
structure Ordinary (p : Pattern) (m i j k : ℕ) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  y : p.y = 2^i
  z : p.z = 2^j
  w : p.w = 2^k
  active : i ∈ lineages m ∧ j ∈ lineages m ∧ k ∈ lineages m
  free : i ∉ lineages p.x ∧ j ∉ lineages p.x ∧ k ∉ lineages p.x
  hidden : ∀ a b c d, AgreeOff i j k a c → AgreeOff i j k b d → p.hidden a b = p.hidden c d

def rotate (i j k : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap i j).trans (Equiv.swap i k)

private theorem rotate_off (i j k t : ℕ) (hi : t ≠ i) (hj : t ≠ j) (hk : t ≠ k) :
    rotate i j k t = t := by
  simp [rotate, Equiv.swap_apply_def, hi,hj,hk]

theorem agreeOff_rotate (i j k a : ℕ) : AgreeOff i j k (permute (rotate i j k) a) a := by
  intro t hi hj hk
  rw [permute_lineages, Finset.mem_map]
  have he := rotate_off i j k t hi hj hk
  constructor
  · rintro ⟨u,hu,hu'⟩
    rwa [← (rotate i j k).injective (hu'.trans he.symm)]
  · exact fun ht => ⟨t,ht,he⟩

variable {p : Pattern} {m i j k : ℕ}

private theorem rotate_membership (h : Ordinary p m i j k) (a : ℕ)
    (hij : i ∈ lineages a ↔ j ∈ lineages a) (hjk : j ∈ lineages a ↔ k ∈ lineages a) :
    permute (rotate i j k) a = a := by
  apply lineages.injective
  rw [permute_lineages]
  ext t
  obtain ⟨u,rfl⟩ := (rotate i j k).surjective t
  rw [show rotate i j k u = (rotate i j k).toEmbedding u from rfl,
    Finset.mem_map', Equiv.coe_toEmbedding]
  by_cases hi : u = i
  · subst u
    simpa [rotate, Equiv.swap_apply_def, h.ij, h.ij.symm, h.jk] using hij
  by_cases hj : u = j
  · subst u
    simpa [rotate, Equiv.swap_apply_def, h.ij.symm] using hjk
  by_cases hk : u = k
  · subst u
    simpa [rotate, Equiv.swap_apply_def, h.ik.symm, h.jk.symm] using (hij.trans hjk).symm
  rw [rotate_off i j k u hi hj hk]

theorem Ordinary.pos (h : Ordinary p m i j k) : 0 < m :=
  (lineages_nonempty _).mp ⟨_, h.active.1⟩

theorem Ordinary.fixed (h : Ordinary p m i j k) : permute (rotate i j k) m = m :=
  rotate_membership h _ (iff_of_true h.active.1 h.active.2.1)
    (iff_of_true h.active.2.1 h.active.2.2)

theorem Ordinary.transports (h : Ordinary p m i j k) : Transports (rotate i j k) p (cycle p) := by
  constructor
  · exact rotate_membership h _ (iff_of_false h.free.1 h.free.2.1)
      (iff_of_false h.free.2.1 h.free.2.2)
  · simp [cycle, h.y, h.z, permute_bit, rotate, Equiv.swap_apply_def, h.ij.symm, h.jk]
  · simp [cycle, h.z, h.w, permute_bit, rotate]
  · simp [cycle, h.w, h.y, permute_bit, rotate, Equiv.swap_apply_def, h.ik.symm, h.jk.symm]
  · intro a b
    exact h.hidden _ _ _ _ (agreeOff_rotate _ _ _ _) (agreeOff_rotate _ _ _ _)

/-- The complete distribution of the contrast is unchanged by averaging
over the rotations of the ordinary marks. -/
theorem Ordinary.cycle_law (h : Ordinary p m i j k) (agg : Bool) (f : ℝ → ℝ) :
    rootTest p m agg .xy .xz f =
      (rootTest p m agg .xy .xz f + rootTest p m agg .xz .xw f +
       rootTest p m agg .xw .xy f) / 3 := by
  have h₁ : rootTest p m agg .xy .xz f = rootTest p m agg .xz .xw f :=
    rootTest_cycle h.transports h.pos h.fixed agg .xz .xw f
  have h₂ : rootTest p m agg .xz .xw f = rootTest p m agg .xw .xy f :=
    rootTest_cycle h.transports h.pos h.fixed agg .xw .xy f
  linarith

theorem Ordinary.zero (h : Ordinary p m i j k) (agg : Bool) (s t : Split) :
    rootTest p m agg s t id = 0 := by
  have h₁ := rootTest_cycle_zero h.transports h.pos h.fixed agg
  have h₂ : rootTest p m agg .xy .xz id = rootTest p m agg .xz .xw id :=
    rootTest_cycle h.transports h.pos h.fixed agg .xz .xw id
  simp only [rootTest_id] at h₁ h₂ ⊢
  cases s <;> cases t <;> linarith

end LocusQuartets.Kingman
