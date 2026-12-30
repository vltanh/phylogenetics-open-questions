module

public import Bicomb.AllocationSharp

@[expose] public noncomputable section

namespace Bicomb.Allocation

open scoped Classical

variable {p : Law} {x c s : Labels}

/-- Relabel a group and its complement independently. -/
theorem combine {c' s' : Labels} (hc : c ⊆ x) (hc' : c' ⊆ x)
    (hs : s = x \ c) (hs' : s' = x \ c') (σ τ : Equiv.Perm ℕ)
    (ha : c.image σ = c') (hb : s.image τ = s') :
    ∃ π : Equiv.Perm ℕ, x.image π = x ∧ c.image π = c' ∧ s.image π = s' ∧
      ∀ i ∈ s, π i = τ i := by
  have hd : Disjoint c s := hs.symm ▸ Finset.disjoint_sdiff
  have hd' : Disjoint c' s' := hs'.symm ▸ Finset.disjoint_sdiff
  let A : ↥c → ℕ := Subtype.val
  let B : ↥s → ℕ := Subtype.val
  have hi : Function.Injective A := Subtype.val_injective
  have hj : Function.Injective B := Subtype.val_injective
  have hf : Function.Injective (Sum.elim A B) :=
    hi.sumElim hj fun i j => Finset.disjoint_iff_ne.mp hd _ i.property _ j.property
  have hg : Function.Injective (Sum.elim (σ ∘ A) (τ ∘ B)) := by
    apply (σ.injective.comp hi).sumElim (τ.injective.comp hj)
    intro i j
    exact Finset.disjoint_iff_ne.mp hd' _ (ha ▸ Finset.mem_image_of_mem σ i.property) _
      (hb ▸ Finset.mem_image_of_mem τ j.property)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  have hπs : ∀ i ∈ s, π i = τ i := fun i hi => hπ (Sum.inr ⟨i, hi⟩)
  have hsπ : s.image π = s' := (Finset.image_congr fun i hi => hπs i hi).trans hb
  have hcπ : c.image π = c' := (Finset.image_congr (f := π) (g := σ)
    (fun i hi => hπ (Sum.inl ⟨i, hi⟩))).trans ha
  refine ⟨π, ?_, hcπ, hsπ, hπs⟩
  have hcs : c ∪ s = x := by rw [hs, Finset.union_sdiff_of_subset hc]
  calc
    x.image π = (c ∪ s).image π := congrArg (Finset.image π) hcs.symm
    _ = x := by rw [Finset.image_union, hcπ, hsπ, hs', Finset.union_sdiff_of_subset hc']

theorem change_group {d : Labels} (hc : c ⊆ x) (hd : d ⊆ x) (hcard : c.card = d.card) :
    ∃ π : Equiv.Perm ℕ, x.image π = x ∧ c.image π = d ∧ (x \ c).image π = x \ d := by
  obtain ⟨σ, ha⟩ := Equiv.Perm.exists_map_finset_eq c d hcard
  obtain ⟨τ, hb⟩ := Equiv.Perm.exists_map_finset_eq (x \ c) (x \ d) (by
    rw [Finset.card_sdiff_of_subset hc, Finset.card_sdiff_of_subset hd, hcard])
  rw [Finset.map_eq_image] at ha hb
  obtain ⟨π, hx, h₁, h₂, _⟩ := combine hc hd rfl rfl σ τ ha hb
  exact ⟨π, hx, h₁, h₂⟩

theorem restrict_image (σ : Equiv.Perm ℕ) (s : Labels) (h : Hierarchy) :
    restrictTree (h.image (Finset.image σ)) (s.image σ) =
      (restrictTree h s).image (Finset.image σ) := by
  simp only [restrictTree, Finset.image_image, Function.comp_def, ← Finset.image_inter _ _ σ.injective]
  change (h.image (Finset.image σ ∘ fun u => u ∩ s)).filter Finset.Nonempty = _
  rw [← Finset.image_image, Finset.filter_image]
  simp only [Finset.image_nonempty]

theorem clade_image (σ : Equiv.Perm ℕ) (c : Labels) (h : Hierarchy) :
    c.image σ ∈ h.image (Finset.image σ) ↔ c ∈ h := by
  rw [Finset.mem_image]
  simp only [(Finset.image_injective σ.injective).eq_iff, exists_eq_right]

theorem mass_image (he : Exchangeable p) (hx : x.Nonempty) (σ : Equiv.Perm ℕ)
    (f : Hierarchy → Prop) :
    mass p (x.image σ) f = mass p x (fun h => f (h.image (Finset.image σ))) := by
  rw [mass, mass, Finset.powerset_image, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective (Finset.image_injective σ.injective)).injOn]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases ha : f (h.image (Finset.image σ)) <;> simp [ha, he x hx h σ]

theorem joint_image (he : Exchangeable p) (hx : x.Nonempty) (σ : Equiv.Perm ℕ) (t : Hierarchy) :
    mass p (x.image σ) (fun h => c.image σ ∈ h ∧
      restrictTree h (s.image σ) = t.image (Finset.image σ)) =
      mass p x (fun h => c ∈ h ∧ restrictTree h s = t) := by
  rw [mass_image he hx]
  simp only [clade_image, restrict_image,
    (Finset.image_injective (Finset.image_injective σ.injective)).eq_iff]

end Bicomb.Allocation
