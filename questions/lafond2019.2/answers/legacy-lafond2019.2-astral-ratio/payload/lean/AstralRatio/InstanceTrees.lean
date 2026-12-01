module

public import AstralRatio.SupportCharts
public import AstralRatio.Construction

@[expose] public section

namespace AstralRatio

open AstralHierarchy

variable {k H m : ℕ}

def blockA (k H m : ℕ) : Finset (Taxon k H m) := (fullA k H m).toFinset
def blockC (k H m : ℕ) : Finset (Taxon k H m) := (fullC k H m).toFinset

theorem fullA_nodup (k H m : ℕ) : (fullA k H m).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange k).map (@pTag_injective k H m),
    (List.nodup_finRange H).map (@bTag_injective k H m), ?_⟩
  simp [List.disjoint_left, pTag, bTag]

theorem fullC_nodup (k H m : ℕ) : (fullC k H m).Nodup :=
  (List.nodup_finRange (m+1)).map (@cTag_injective k H m)

theorem tailD_nodup (k H m : ℕ) : (tailD k H m).Nodup := by
  exact ((List.nodup_finRange m).map (Fin.castSucc_injective m)).map (@dTag_injective k H m)

theorem blockA_card (k H m : ℕ) : (blockA k H m).card = k + H := by
  calc
    (blockA k H m).card = (fullA k H m).length :=
      List.toFinset_card_of_nodup (fullA_nodup k H m)
    _ = k + H := by simp [fullA]

theorem blockC_card (k H m : ℕ) : (blockC k H m).card = m + 1 := by
  calc
    (blockC k H m).card = (fullC k H m).length :=
      List.toFinset_card_of_nodup (fullC_nodup k H m)
    _ = m + 1 := by simp [fullC]

theorem blockC_nonempty (k H m : ℕ) : (blockC k H m).Nonempty := by
  apply Finset.card_pos.mp
  rw [blockC_card]
  omega

theorem root_not_blockA (k H m : ℕ) : rootTaxon k H m ∉ blockA k H m := by
  simp [rootTaxon, blockA, fullA, pTag, bTag, dTag]

theorem root_not_blockC (k H m : ℕ) : rootTaxon k H m ∉ blockC k H m := by
  simp [rootTaxon, blockC, fullC, cTag, dTag]

theorem blockA_subset_source (k H m : ℕ) : blockA k H m ⊆
    (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m) := by
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun he => root_not_blockA k H m (he ▸ hx), Finset.mem_univ x⟩

theorem blockC_subset_source (k H m : ℕ) : blockC k H m ⊆
    (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m) := by
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun he => root_not_blockC k H m (he ▸ hx), Finset.mem_univ x⟩

theorem fullA_nonempty (k H m : ℕ) (hk : 2 ≤ k) : fullA k H m ≠ [] := by
  intro he
  let i : Fin k := ⟨0, by omega⟩
  have hi : pTag i ∈ fullA k H m := by simp [fullA, pTag, bTag]
  simpa [he] using hi

theorem fullC_nonempty (k H m : ℕ) : fullC k H m ≠ [] := by
  intro he
  let i : Fin (m+1) := ⟨0, by omega⟩
  have hi : cTag i ∈ fullC k H m := by simp [fullC, cTag]
  simpa [he] using hi

theorem fullA_minus_nonempty (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    (fullA k H m).filter (fun x => x ≠ pTag i) ≠ [] := by
  have hj : ∃ j : Fin k, j ≠ i := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro he
      have hv := congrArg Fin.val he
      simp only at hv
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro he
      have hv := congrArg Fin.val he
      simp only at hv
      omega
  obtain ⟨j, hji⟩ := hj
  have htag : pTag j ≠ (pTag i : Taxon k H m) := fun he => hji (pTag_injective he)
  intro he
  have hm : pTag j ∈ (fullA k H m).filter (fun x => x ≠ pTag i) := by
    simp [fullA, pTag, bTag, htag, hji]
  rw [he] at hm
  exact List.not_mem_nil hm

@[simp] theorem pTag_mem_blockA (i : Fin k) : pTag i ∈ blockA k H m := by
  simp [blockA, fullA, pTag, bTag]

@[simp] theorem pTag_not_blockC (i : Fin k) : pTag i ∉ blockC k H m := by
  simp [blockC, fullC, pTag, cTag]

theorem blockA_blockC_disjoint (k H m : ℕ) : Disjoint (blockA k H m) (blockC k H m) := by
  simp [blockA, blockC, fullA, fullC, Finset.disjoint_left, pTag, bTag, cTag]

theorem tailD_blocks_disjoint (k H m : ℕ) :
    Disjoint (tailD k H m).toFinset (blockA k H m ∪ blockC k H m) := by
  simp [blockA, blockC, fullA, fullC, tailD, Finset.disjoint_left,
    pTag, bTag, cTag, dTag]

theorem mem_tailD_dTag (j : Fin (m+1)) :
    dTag j ∈ tailD k H m ↔ j ≠ Fin.last m := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    obtain ⟨u, hu, hue⟩ := List.mem_map.mp hi
    have hei : i = j := dTag_injective he
    intro hj
    have hv := congrArg Fin.val ((hue.trans hei).trans hj)
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    have hb := u.isLt
    omega
  · intro hj
    have hval : j.val < m := by
      have hb := j.isLt
      have hn : j.val ≠ m := by
        intro he
        apply hj
        exact Fin.ext he
      omega
    refine List.mem_map.mpr ⟨Fin.castSucc ⟨j.val, hval⟩, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨⟨j.val, hval⟩, List.mem_finRange _, rfl⟩
    · apply congrArg dTag
      exact Fin.ext rfl

theorem source_leaf_set (k H m : ℕ) :
    (tailD k H m).toFinset ∪ (blockA k H m ∪ blockC k H m) =
      (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m) := by
  ext x
  rcases x with (i | j) | (u | v)
  · simp [tailD, blockA, blockC, fullA, fullC, rootTaxon, pTag, bTag, cTag, dTag]
  · simp [tailD, blockA, blockC, fullA, fullC, rootTaxon, pTag, bTag, cTag, dTag]
  · simp [tailD, blockA, blockC, fullA, fullC, rootTaxon, pTag, bTag, cTag, dTag]
  · simpa [blockA, blockC, fullA, fullC, rootTaxon, pTag, bTag, cTag, dTag]
      using (mem_tailD_dTag (k := k) (H := H) v)

/-- Total extraction from an optional literal tree. The fallback is never used
    by any nonempty component below, as proved in the three specification lemmas. -/
def treeOrLeaf {α : Type*} (fallback : α) (t : Option (AstralHierarchy.Tree α)) :
    AstralHierarchy.Tree α :=
  t.getD (.leaf fallback)

def Ainstance (k H m : ℕ) (hk : 2 ≤ k) : AstralHierarchy.Tree (Taxon k H m) :=
  treeOrLeaf (pTag ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk⟩) (optComb (fullA k H m))

def Cinstance (k H m : ℕ) : AstralHierarchy.Tree (Taxon k H m) :=
  treeOrLeaf (cTag ⟨0, Nat.zero_lt_succ m⟩) (optComb (fullC k H m))

def AminusInstance (k H m : ℕ) (_hk : 2 ≤ k) (i : Fin k) : AstralHierarchy.Tree (Taxon k H m) :=
  treeOrLeaf (pTag i) (optComb ((fullA k H m).filter (fun x => x ≠ pTag i)))

theorem Ainstance_spec (k H m : ℕ) (hk : 2 ≤ k) :
    optComb (fullA k H m) = some (Ainstance k H m hk) := by
  obtain ⟨t, ht⟩ := optComb_some (fullA k H m) (fullA_nonempty k H m hk)
  simp [Ainstance, ht, treeOrLeaf]

theorem Cinstance_spec (k H m : ℕ) : optComb (fullC k H m) = some (Cinstance k H m) := by
  obtain ⟨t, ht⟩ := optComb_some (fullC k H m) (fullC_nonempty k H m)
  simp [Cinstance, ht, treeOrLeaf]

theorem AminusInstance_spec (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    optComb ((fullA k H m).filter (fun x => x ≠ pTag i)) =
      some (AminusInstance k H m hk i) := by
  obtain ⟨t, ht⟩ := optComb_some ((fullA k H m).filter (fun x => x ≠ pTag i))
    (fullA_minus_nonempty k H m hk i)
  rw [AminusInstance, ht]
  rfl

theorem leaves_Ainstance (k H m : ℕ) (hk : 2 ≤ k) :
    leaves (Ainstance k H m hk) = blockA k H m := by
  simpa only [Ainstance_spec k H m hk, optLeaves, blockA] using optComb_leaves (fullA k H m)

theorem leaves_Cinstance (k H m : ℕ) : leaves (Cinstance k H m) = blockC k H m := by
  simpa only [Cinstance_spec, optLeaves, blockC] using optComb_leaves (fullC k H m)

theorem leaves_AminusInstance (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    leaves (AminusInstance k H m hk i) = (blockA k H m).erase (pTag i) := by
  have h := optComb_leaves ((fullA k H m).filter (fun x => x ≠ pTag i))
  rw [AminusInstance_spec k H m hk i, optLeaves] at h
  rw [h]
  ext x
  simp [blockA, and_comm]

theorem Ainstance_valid (k H m : ℕ) (hk : 2 ≤ k) : Valid (Ainstance k H m hk) :=
  optComb_valid _ (fullA_nodup k H m) _ (Ainstance_spec k H m hk)

theorem Cinstance_valid (k H m : ℕ) : Valid (Cinstance k H m) :=
  optComb_valid _ (fullC_nodup k H m) _ (Cinstance_spec k H m)

theorem AminusInstance_valid (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    Valid (AminusInstance k H m hk i) :=
  optComb_valid _ ((fullA_nodup k H m).filter _) _ (AminusInstance_spec k H m hk i)

def centralInstance (k H m : ℕ) (hk : 2 ≤ k) : AstralHierarchy.Tree (Taxon k H m) :=
  central (tailD k H m) (Ainstance k H m hk) (Cinstance k H m)

def inputInstance (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) : AstralHierarchy.Tree (Taxon k H m) :=
  relocated (tailD k H m) (AminusInstance k H m hk i) (Cinstance k H m) (pTag i)

theorem centralInstance_opt (k H m : ℕ) (hk : 2 ≤ k) :
    optCentral (fullA k H m) (fullC k H m) (tailD k H m) =
      some (centralInstance k H m hk) := by
  simp [optCentral, Ainstance_spec k H m hk, Cinstance_spec, join,
    prependOpt_some, centralInstance, central]

theorem inputInstance_opt (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    optRelocated (fullA k H m) (fullC k H m) (tailD k H m) (pTag i) =
      some (inputInstance k H m hk i) := by
  rw [optRelocated, AminusInstance_spec k H m hk i, Cinstance_spec]
  simp [join, prependOpt_some, inputInstance, relocated]

theorem centralInstance_valid (k H m : ℕ) (hk : 2 ≤ k) :
    Valid (centralInstance k H m hk) := by
  exact optCentral_valid _ _ _ (fullA_nonempty k H m hk) (fullC_nonempty k H m)
    (fullA_nodup k H m) (fullC_nodup k H m) (tailD_nodup k H m)
    (blockA_blockC_disjoint k H m) (tailD_blocks_disjoint k H m)
    _ (centralInstance_opt k H m hk)

theorem inputInstance_valid (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    Valid (inputInstance k H m hk i) := by
  exact relocated_valid (tailD k H m) (AminusInstance k H m hk i)
    (Cinstance k H m) (pTag i) (blockA k H m) (blockC k H m)
    (pTag_mem_blockA i) (leaves_AminusInstance k H m hk i) (leaves_Cinstance k H m)
    (AminusInstance_valid k H m hk i) (Cinstance_valid k H m)
    (blockA_blockC_disjoint k H m) (tailD_nodup k H m) (tailD_blocks_disjoint k H m)

theorem leaves_centralInstance (k H m : ℕ) (hk : 2 ≤ k) :
    leaves (centralInstance k H m hk) =
      (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m) := by
  simpa [centralInstance, central, leaves_prepend, leaves,
    leaves_Ainstance, leaves_Cinstance] using source_leaf_set k H m

theorem leaves_inputInstance (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    leaves (inputInstance k H m hk i) =
      (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m) := by
  exact (relocated_leaves (tailD k H m) (AminusInstance k H m hk i)
    (Cinstance k H m) (pTag i) (blockA k H m) (blockC k H m)
    (pTag_mem_blockA i) (leaves_AminusInstance k H m hk i)
    (leaves_Cinstance k H m)).trans (source_leaf_set k H m)

/-- The actual central tree realizes every truth-table entry on its literal taxa. -/
theorem centralInstance_state (hk : 2 ≤ k) (q : Support k H (m+1)) :
    stateOn (some (centralInstance k H m hk)) (quartetEmbedding q) = truth q := by
  rw [← centralInstance_opt k H m hk]
  obtain ⟨hA, hC, hD⟩ := support_chart_lists q
  exact central_state_chart _ _ _ _ _ _ _ (quartetEmbedding_injective q) hA hC hD

/-- The k literal relocated input trees realize the complete counted profile. -/
theorem inputInstance_state (hk : 2 ≤ k) (q : Support k H (m+1)) (i : Fin k) :
    stateOn (some (inputInstance k H m hk i)) (quartetEmbedding q) = ballot q i := by
  rw [← inputInstance_opt k H m hk i]
  obtain ⟨hA, hC, hD⟩ := support_chart_lists q
  cases hp : position q i with
  | none =>
    rw [unselected_state _ _ _ _ _ (unselected_not_mem q i hp)]
    simpa [ballot, hp, truth] using
      central_state_chart _ _ _ _ _ _ _ (quartetEmbedding_injective q) hA hC hD
  | some s =>
    have h := relocated_state_chart _ _ _ _ _ _ _ (quartetEmbedding_injective q) hA hC hD s
    rw [position_embedding q i s hp] at h
    simpa [ballot, hp] using h

end AstralRatio
