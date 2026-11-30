import RarefactionSpectrum.ShapeSampling

namespace RarefactionSpectrum.Shape

theorem iso_leaf_iff {t s : Shape} (h : Iso t s) : t = leaf ↔ s = leaf := by
  cases h <;> simp

theorem iso_leaves {t s : Shape} (h : Iso t s) : leaves t = leaves s := by
  induction h with
  | leaf => rfl
  | same h₁ h₂ ih₁ ih₂ => simp only [leaves, ih₁, ih₂]
  | swap h₁ h₂ ih₁ ih₂ => simp only [leaves, ih₁, ih₂, Nat.add_comm]

theorem iso_cherries {t s : Shape} (h : Iso t s) : cherries t = cherries s := by
  induction h with
  | leaf => rfl
  | same h₁ h₂ ih₁ ih₂ =>
    simp only [cherries, iso_leaf_iff h₁, iso_leaf_iff h₂, ih₁, ih₂]
  | swap h₁ h₂ ih₁ ih₂ =>
    simp only [cherries, iso_leaf_iff h₁, iso_leaf_iff h₂, ih₁, ih₂, and_comm]
    omega

theorem iso_five_cherry_mass {t s : Shape} (h : Iso t s) :
    fiveCherryMass t = fiveCherryMass s := by
  induction h with
  | leaf => rfl
  | same h₁ h₂ ih₁ ih₂ =>
    have hl := iso_leaves (Iso.same h₁ h₂)
    have hc := iso_cherries (Iso.same h₁ h₂)
    simp only [fiveCherryMass, hl, hc, ih₁, ih₂]
  | swap h₁ h₂ ih₁ ih₂ =>
    have hl := iso_leaves (Iso.swap h₁ h₂)
    have hc := iso_cherries (Iso.swap h₁ h₂)
    simp only [fiveCherryMass, hl, hc, ih₁, ih₂]
    omega

theorem gadget_sizes : sizes firstGadget = sizes secondGadget := by decide
theorem gadget_leaves : leaves firstGadget = 9 ∧ leaves secondGadget = 9 := by decide
theorem gadget_mass : fiveCherryMass firstGadget = 2 ∧
    fiveCherryMass secondGadget = 1 := by decide

theorem grow_leaves (k : ℕ) (t : Shape) : leaves (grow k t) = leaves t + k := by
  induction k with
  | zero => simp [grow]
  | succ k ih => simp [grow, leaves, ih, Nat.add_assoc]

theorem grow_sizes_eq (k : ℕ) (t s : Shape) (hl : leaves t = leaves s)
    (hs : sizes t = sizes s) : sizes (grow k t) = sizes (grow k s) := by
  induction k with
  | zero => simpa [grow] using hs
  | succ k ih => simp only [grow, sizes, grow_leaves, hl, ih]

theorem grow_five_cherry_mass (k : ℕ) (t : Shape) (ht : 5 < leaves t) :
    fiveCherryMass (grow k t) = fiveCherryMass t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : leaves (fork (grow k t) leaf) ≠ 5 := by
      simp only [leaves, grow_leaves]
      omega
    simp only [grow, fiveCherryMass, if_neg hn, zero_add, Nat.add_zero, ih]

/-- Theorem 7: all leaf counts at least nine admit distinct unit-edge binary shapes
with identical rooted and unrooted mean curves, at every sample depth. -/
theorem growing_ambiguity (k : ℕ) :
    leaves (grow k firstGadget) = 9+k ∧ leaves (grow k secondGadget) = 9+k ∧
    sizes (grow k firstGadget) = sizes (grow k secondGadget) ∧
    (∀ m, rootedMean (grow k firstGadget) m = rootedMean (grow k secondGadget) m ∧
      unrootedMean (grow k firstGadget) m = unrootedMean (grow k secondGadget) m) ∧
    ¬Iso (grow k firstGadget) (grow k secondGadget) := by
  have hl : leaves firstGadget = leaves secondGadget := gadget_leaves.1.trans gadget_leaves.2.symm
  have hs := grow_sizes_eq k firstGadget secondGadget hl gadget_sizes
  refine ⟨?_, ?_, hs, ?_, ?_⟩
  · rw [grow_leaves, gadget_leaves.1]
  · rw [grow_leaves, gadget_leaves.2]
  · intro m
    have hgl : leaves (grow k firstGadget) = leaves (grow k secondGadget) := by
      simp only [grow_leaves, hl]
    constructor
    · unfold rootedMean
      rw [hs, hgl]
    · unfold unrootedMean
      rw [hs, hgl]
  · intro hi
    have he := iso_five_cherry_mass hi
    rw [grow_five_cherry_mass k firstGadget (by rw [gadget_leaves.1]; omega),
      grow_five_cherry_mass k secondGadget (by rw [gadget_leaves.2]; omega),
      gadget_mass.1, gadget_mass.2] at he
    omega

/-- The same ambiguity is equality of actual sampled-subset expectations on explicit descendant cuts. -/
theorem growing_actual_ambiguity (k m : ℕ) (hm0 : 0 < m) (hm : m ≤ 9+k) :
    sampleMean (Finset.range (9+k)) m (rootedListPD (cutList (grow k firstGadget) 0)) =
      sampleMean (Finset.range (9+k)) m (rootedListPD (cutList (grow k secondGadget) 0)) ∧
    sampleMean (Finset.range (9+k)) m
      (unrootedListPD (Finset.range (9+k)) (cutList (grow k firstGadget) 0)) =
      sampleMean (Finset.range (9+k)) m
      (unrootedListPD (Finset.range (9+k)) (cutList (grow k secondGadget) 0)) := by
  have hs := growing_ambiguity k
  have hr₁ := rootedMean_is_sampleMean (grow k firstGadget) m (by rw [hs.1]; exact hm)
  have hr₂ := rootedMean_is_sampleMean (grow k secondGadget) m (by rw [hs.2.1]; exact hm)
  have hu₁ := unrootedMean_is_sampleMean (grow k firstGadget) m hm0 (by rw [hs.1]; exact hm)
  have hu₂ := unrootedMean_is_sampleMean (grow k secondGadget) m hm0 (by rw [hs.2.1]; exact hm)
  rw [hs.1] at hr₁ hu₁
  rw [hs.2.1] at hr₂ hu₂
  exact ⟨hr₁.trans ((hs.2.2.2.1 m).1.trans hr₂.symm),
    hu₁.trans ((hs.2.2.2.1 m).2.trans hu₂.symm)⟩

end RarefactionSpectrum.Shape
