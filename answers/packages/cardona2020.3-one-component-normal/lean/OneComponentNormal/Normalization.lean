module

public import OneComponentNormal.Basic

@[expose] public section

namespace OneComponentNormal.Core

/-- Order every binary branch by its smallest ordinary descendant. -/
def normalize : Core → Core
  | leaf a => leaf a
  | mark r t => mark r (normalize t)
  | fork t u => if t.minLeaf < u.minLeaf then fork (normalize t) (normalize u)
      else fork (normalize u) (normalize t)

@[simp] theorem leaves_normalize (t : Core) : t.normalize.leaves = t.leaves := by
  induction t with
  | leaf a => rfl
  | mark r t ih => exact ih
  | fork t u iht ihu =>
    by_cases h : t.minLeaf < u.minLeaf <;>
      simp [normalize, h, iht, ihu, add_comm]

@[simp] theorem marks_normalize (t : Core) : t.normalize.marks = t.marks := by
  induction t with
  | leaf a => rfl
  | mark r t ih => simp [normalize, ih]
  | fork t u iht ihu =>
    by_cases h : t.minLeaf < u.minLeaf <;>
      simp [normalize, h, iht, ihu, add_comm]

@[simp] theorem minLeaf_normalize (t : Core) : t.normalize.minLeaf = t.minLeaf := by
  induction t with
  | leaf a => rfl
  | mark r t ih => exact ih
  | fork t u iht ihu =>
    by_cases h : t.minLeaf < u.minLeaf <;>
      simp [normalize, h, minLeaf, iht, ihu, min_comm]

@[simp] theorem normal_normalize_iff (t : Core) : t.normalize.Normal ↔ t.Normal := by
  induction t with
  | leaf a => rfl
  | mark r t ih => simp [normalize, Normal, ih]
  | fork t u iht ihu =>
    by_cases h : t.minLeaf < u.minLeaf <;>
      simp [normalize, h, Normal, iht, ihu, and_comm]

/-- Normalization does not change the underlying unordered core. -/
theorem iso_normalize (t : Core) : Iso t t.normalize := by
  induction t with
  | leaf a => exact Iso.leaf a
  | mark r t ih => exact Iso.mark ih
  | fork t u iht ihu =>
    by_cases h : t.minLeaf < u.minLeaf
    · simpa [normalize, h] using Iso.fork iht ihu
    · simpa [normalize, h] using Iso.swap iht ihu

/-- Distinct ordinary labels force a strict ordering at every binary branch. -/
theorem canonical_normalize {t : Core} (h : t.leaves.Nodup) : t.normalize.Canonical := by
  induction t with
  | leaf a => trivial
  | mark r t ih => exact ih h
  | fork t u iht ihu =>
    have ht : t.leaves.Nodup := Multiset.nodup_of_le (Multiset.le_add_right ..) h
    have hu : u.leaves.Nodup := Multiset.nodup_of_le (Multiset.le_add_left ..) h
    have hneq : t.minLeaf ≠ u.minLeaf := by
      intro heq
      have hn := Multiset.nodup_iff_count_le_one.mp h t.minLeaf
      have hc₁ : 0 < Multiset.count t.minLeaf t.leaves :=
        Multiset.count_pos.mpr (minLeaf_mem t)
      have hc₂ : 0 < Multiset.count t.minLeaf u.leaves :=
        Multiset.count_pos.mpr (by simpa [heq] using minLeaf_mem u)
      simp only [leaves_fork, Multiset.count_add] at hn
      omega
    by_cases hlt : t.minLeaf < u.minLeaf
    · simpa [normalize, hlt, Canonical] using And.intro hlt (And.intro (iht ht) (ihu hu))
    · have hgt : u.minLeaf < t.minLeaf := by omega
      simpa [normalize, hlt, Canonical] using And.intro hgt (And.intro (ihu hu) (iht ht))

theorem Iso.symm {t u : Core} (h : Iso t u) : Iso u t := by
  induction h with
  | leaf a => exact Iso.leaf a
  | mark h ih => exact Iso.mark ih
  | fork h₁ h₂ ih₁ ih₂ => exact Iso.fork ih₁ ih₂
  | swap h₁ h₂ ih₁ ih₂ => exact Iso.swap ih₂ ih₁

theorem Iso.trans {t u v : Core} (h : Iso t u) (g : Iso u v) : Iso t v := by
  induction h generalizing v with
  | leaf a => exact g
  | mark h ih =>
    cases g with
    | mark g => exact Iso.mark (ih g)
  | fork h₁ h₂ ih₁ ih₂ =>
    cases g with
    | fork g₁ g₂ => exact Iso.fork (ih₁ g₁) (ih₂ g₂)
    | swap g₁ g₂ => exact Iso.swap (ih₁ g₁) (ih₂ g₂)
  | swap h₁ h₂ ih₁ ih₂ =>
    cases g with
    | fork g₁ g₂ => exact Iso.swap (ih₁ g₂) (ih₂ g₁)
    | swap g₁ g₂ => exact Iso.fork (ih₁ g₂) (ih₂ g₁)

/-- An arbitrary valid unordered core has a unique canonical representative. -/
theorem unique_canonical_representative {t : Core} (h : t.leaves.Nodup) :
    ∃! u : Core, u.Canonical ∧ Iso t u := by
  refine ⟨t.normalize, ⟨canonical_normalize h, iso_normalize t⟩, ?_⟩
  intro u hu
  exact (canonical_iso_iff_eq hu.1 (canonical_normalize h)).mp
    (hu.2.symm.trans (iso_normalize t))

end OneComponentNormal.Core
