module

public import OneComponentNormal.Normalization
public import OneComponentNormal.Recurrence
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace OneComponentNormal.Core

/-- Rename the two independent sorts of labels in a marked core. -/
def rename (σ τ : ℕ → ℕ) : Core → Core
  | leaf a => leaf (σ a)
  | mark r t => mark (τ r) (rename σ τ t)
  | fork t u => fork (rename σ τ t) (rename σ τ u)

@[simp] theorem leaves_rename (σ τ : ℕ → ℕ) (t : Core) :
    (rename σ τ t).leaves = t.leaves.map σ := by
  induction t with
  | leaf a => simp [rename]
  | mark r t ih => simpa [rename] using ih
  | fork t u iht ihu => simp [rename, iht, ihu]

@[simp] theorem marks_rename (σ τ : ℕ → ℕ) (t : Core) :
    (rename σ τ t).marks = t.marks.map τ := by
  induction t with
  | leaf a => simp [rename]
  | mark r t ih => simp [rename, ih]
  | fork t u iht ihu => simp [rename, iht, ihu]

@[simp] theorem normal_rename_iff (σ τ : ℕ → ℕ) (ht : Function.Injective τ)
    (t : Core) : (rename σ τ t).Normal ↔ t.Normal := by
  induction t with
  | leaf a => rfl
  | mark r t ih =>
    simp only [rename, Normal, marks_rename, ih]
    rw [Multiset.mem_map_of_injective ht]
  | fork t u iht ihu => simp [rename, Normal, iht, ihu]

theorem Iso.rename {t u : Core} (h : Iso t u) (σ τ : ℕ → ℕ) :
    Iso (rename σ τ t) (rename σ τ u) := by
  induction h with
  | leaf a => exact Iso.leaf _
  | mark h ih => exact Iso.mark ih
  | fork h₁ h₂ ih₁ ih₂ => exact Iso.fork ih₁ ih₂
  | swap h₁ h₂ ih₁ ih₂ => exact Iso.swap ih₁ ih₂

@[simp] theorem rename_inverse (σ τ : Equiv.Perm ℕ) (t : Core) :
    rename σ.symm τ.symm (rename σ τ t) = t := by
  induction t with
  | leaf a => simp [rename]
  | mark r t ih => simp [rename, ih]
  | fork t u iht ihu => simp [rename, iht, ihu]

/-- Restore canonical child order after arbitrary permutations of labels. -/
def relabel (σ τ : Equiv.Perm ℕ) (t : Core) : Core :=
  (rename σ τ t).normalize

@[simp] theorem leaves_relabel (σ τ : Equiv.Perm ℕ) (t : Core) :
    (relabel σ τ t).leaves = t.leaves.map σ := by simp [relabel]

@[simp] theorem marks_relabel (σ τ : Equiv.Perm ℕ) (t : Core) :
    (relabel σ τ t).marks = t.marks.map τ := by simp [relabel]

@[simp] theorem normal_relabel_iff (σ τ : Equiv.Perm ℕ) (t : Core) :
    (relabel σ τ t).Normal ↔ t.Normal := by
  simp [relabel, normal_rename_iff, τ.injective]

theorem canonical_relabel (σ τ : Equiv.Perm ℕ) {t : Core} (ht : t.leaves.Nodup) :
    (relabel σ τ t).Canonical := by
  apply canonical_normalize
  simpa using ht.map σ.injective

/-- Renaming and then renaming back preserves the unique canonical representative. -/
theorem relabel_inverse (σ τ : Equiv.Perm ℕ) {t : Core}
    (ht : t.leaves.Nodup) (hc : t.Canonical) :
    relabel σ.symm τ.symm (relabel σ τ t) = t := by
  have hn : (relabel σ τ t).leaves.Nodup := by
    simpa using ht.map σ.injective
  apply (canonical_iso_iff_eq (canonical_relabel σ.symm τ.symm hn) hc).mp
  have hi := ((iso_normalize (rename σ τ t)).symm).rename σ.symm τ.symm
  have hi' : Iso (rename σ.symm τ.symm (relabel σ τ t)) t := by
    simpa [relabel] using hi
  exact (iso_normalize _).symm.trans hi'

theorem Profile.relabel {U : Finset ℕ} {M : Multiset ℕ} {t : Core}
    (h : Profile U M t) (σ τ : Equiv.Perm ℕ) :
    Profile (U.map σ.toEmbedding) (M.map τ) (relabel σ τ t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h.1]
  · simp [h.2.1]
  · exact (normal_relabel_iff σ τ t).mpr h.2.2.1
  · apply canonical_relabel
    rw [h.1]
    exact U.nodup

/-- The exact number of normal cores does not depend on the names or order of labels. -/
theorem profileCount_relabel (U : Finset ℕ) (M : Multiset ℕ)
    (σ τ : Equiv.Perm ℕ) :
    profileCount (U.map σ.toEmbedding) (M.map τ) = profileCount U M := by
  unfold profileCount
  symm
  apply Finset.card_bij (fun t _ => relabel σ τ t)
  · intro t ht
    exact (mem_profileObjects_iff _ _ _).mpr
      (((mem_profileObjects_iff _ _ _).mp ht).relabel σ τ)
  · intro t ht u hu he
    have ht' := (mem_profileObjects_iff _ _ _).mp ht
    have hu' := (mem_profileObjects_iff _ _ _).mp hu
    have hit : relabel σ.symm τ.symm (relabel σ τ t) = t :=
      relabel_inverse σ τ (ht'.1 ▸ U.nodup) ht'.2.2.2
    have hiu : relabel σ.symm τ.symm (relabel σ τ u) = u :=
      relabel_inverse σ τ (hu'.1 ▸ U.nodup) hu'.2.2.2
    simpa [hit, hiu] using congrArg (relabel σ.symm τ.symm) he
  · intro t ht
    have ht' := (mem_profileObjects_iff _ _ _).mp ht
    refine ⟨relabel σ.symm τ.symm t, ?_, ?_⟩
    · apply (mem_profileObjects_iff _ _ _).mpr
      have hh := ht'.relabel σ.symm τ.symm
      have hU : (U.map σ.toEmbedding).map σ.symm.toEmbedding = U := by
        ext a
        simp
      simpa [hU] using hh
    · simpa using relabel_inverse σ.symm τ.symm
        (ht'.1 ▸ (U.map σ.toEmbedding).nodup) ht'.2.2.2

/-- A single permutation can rename two disjoint label classes simultaneously. -/
theorem exists_perm_map_pair (S D S' D' : Finset ℕ)
    (hSD : Disjoint S D) (hSD' : Disjoint S' D')
    (hS : S.card = S'.card) (hD : D.card = D'.card) :
    ∃ τ : Equiv.Perm ℕ, S.map τ.toEmbedding = S' ∧ D.map τ.toEmbedding = D' := by
  classical
  let eS := S.equivOfCardEq hS
  let eD := D.equivOfCardEq hD
  let f : S ⊕ D → ℕ := fun x => ((Equiv.Finset.union S D hSD) x).val
  let g : S ⊕ D → ℕ := fun x =>
    ((Equiv.Finset.union S' D' hSD') ((eS.sumCongr eD) x)).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Equiv.Finset.union S D hSD).injective
  have hg : Function.Injective g :=
    Subtype.val_injective.comp
      ((Equiv.Finset.union S' D' hSD').injective.comp (eS.sumCongr eD).injective)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨τ, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      have he := hτ (Sum.inl ⟨a, ha⟩)
      change τ a = (eS ⟨a, ha⟩).val at he
      change τ a ∈ S'
      rw [he]
      exact (eS ⟨a, ha⟩).property
    · simp [hS]
  · apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      have he := hτ (Sum.inr ⟨a, ha⟩)
      change τ a = (eD ⟨a, ha⟩).val at he
      change τ a ∈ D'
      rw [he]
      exact (eD ⟨a, ha⟩).property
    · simp [hD]

theorem count_eq_profileCount (U S D : Finset ℕ) :
    count U S D = profileCount U (S.val + D.val + D.val) := by
  unfold count profileCount
  congr 1
  ext t
  rw [mem_objects_iff, mem_profileObjects_iff]
  rfl

/-- Pending and completed reticulation labels are interchangeable within each class. -/
theorem count_eq_of_card_eq (U S D U' S' D' : Finset ℕ)
    (hSD : Disjoint S D) (hSD' : Disjoint S' D')
    (hU : U.card = U'.card) (hS : S.card = S'.card) (hD : D.card = D'.card) :
    count U S D = count U' S' D' := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq U U' hU
  obtain ⟨τ, hτS, hτD⟩ := exists_perm_map_pair S D S' D' hSD hSD' hS hD
  rw [count_eq_profileCount, count_eq_profileCount]
  have hh := profileCount_relabel U (S.val + D.val + D.val) σ τ
  have hs : S.val.map τ = S'.val := by
    simpa using congrArg Finset.val hτS
  have hd : D.val.map τ = D'.val := by
    simpa using congrArg Finset.val hτD
  simpa [hσ, Multiset.map_add, hs, hd] using hh.symm

/-- A representative count indexed only by the three profile cardinalities. -/
def scalarCount (o s d : ℕ) : ℕ :=
  count (Finset.range o) (Finset.range s)
    ((Finset.range d).map ⟨fun x => s + x, fun _ _ h => Nat.add_left_cancel h⟩)

/-- Cardinality compression is exact for every normal one-component profile. -/
theorem count_eq_scalarCount (U S D : Finset ℕ) (hSD : Disjoint S D) :
    count U S D = scalarCount U.card S.card D.card := by
  unfold scalarCount
  apply count_eq_of_card_eq _ _ _ _ _ _ hSD
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hy
    have hx' : x < S.card := Finset.mem_range.mp hx
    change S.card + y = x at he
    omega
  · simp
  · simp
  · simp

/-- Choosing reticulation taxa contributes exactly one binomial factor. -/
theorem networkCount_eq_choose_mul (X : Finset ℕ) (k : ℕ) :
    networkCount X k = X.card.choose k * scalarCount (X.card - k) 0 k := by
  rw [networkCount_eq_sum]
  calc
    _ = ∑ _D ∈ X.powersetCard k, scalarCount (X.card - k) 0 k := by
      apply Finset.sum_congr rfl
      intro D hD
      rcases Finset.mem_powersetCard.mp hD with ⟨hDX, hcard⟩
      rw [count_eq_scalarCount _ _ _ (Finset.disjoint_empty_left _)]
      simp [Finset.card_sdiff_of_subset hDX, hcard]
    _ = _ := by simp

end OneComponentNormal.Core
