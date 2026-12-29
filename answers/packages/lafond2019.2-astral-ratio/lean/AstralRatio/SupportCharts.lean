module

public import AstralRatio.Profile
public import AstralRatio.Charts

@[expose] public section

namespace AstralRatio

open AstralHierarchy

/-- Four disjoint taxon blocks; writing M=m+1 includes every positive block size. -/
abbrev Taxon (k H m : ℕ) := (Fin k ⊕ Fin H) ⊕ (Fin (m+1) ⊕ Fin (m+1))

variable {k H m : ℕ}

def pTag (i : Fin k) : Taxon k H m := Sum.inl (Sum.inl i)
def bTag (i : Fin H) : Taxon k H m := Sum.inl (Sum.inr i)
def cTag (i : Fin (m+1)) : Taxon k H m := Sum.inr (Sum.inl i)
def dTag (i : Fin (m+1)) : Taxon k H m := Sum.inr (Sum.inr i)

theorem pTag_injective : Function.Injective (@pTag k H m) := by
  intro i j h; simpa [pTag] using h
theorem bTag_injective : Function.Injective (@bTag k H m) := by
  intro i j h; simpa [bTag] using h
theorem cTag_injective : Function.Injective (@cTag k H m) := by
  intro i j h; simpa [cTag] using h
theorem dTag_injective : Function.Injective (@dTag k H m) := by
  intro i j h; simpa [dTag] using h

def fullA (k H m : ℕ) : List (Taxon k H m) :=
  (List.finRange k).map pTag ++ (List.finRange H).map bTag
def fullC (k H m : ℕ) : List (Taxon k H m) := (List.finRange (m+1)).map cTag
def fullD (k H m : ℕ) : List (Taxon k H m) := (List.finRange (m+1)).map dTag
def tailD (k H m : ℕ) : List (Taxon k H m) :=
  ((List.finRange m).map Fin.castSucc).map dTag
def rootTaxon (k H m : ℕ) : Taxon k H m := dTag (Fin.last m)

theorem fullD_split (k H m : ℕ) :
    fullD k H m = tailD k H m ++ [rootTaxon k H m] := by
  simp [fullD, tailD, rootTaxon, List.finRange_succ_last]

def selectedA (q : Support k H (m+1)) : List (Taxon k H m) :=
  (selectedList q).map pTag ++ (sortFinset (bSet q)).map bTag
def selectedC (q : Support k H (m+1)) : List (Taxon k H m) :=
  ((cSet q).sort (· ≤ ·)).map cTag
def selectedD (q : Support k H (m+1)) : List (Taxon k H m) :=
  ((dSet q).sort (· ≤ ·)).map dTag
def quartetList (q : Support k H (m+1)) : List (Taxon k H m) :=
  selectedA q ++ selectedC q ++ selectedD q

@[simp] theorem selectedA_length (q : Support k H (m+1)) :
    (selectedA q).length = (aCount q).val := by
  rw [selectedA, List.length_append, List.length_map, List.length_map,
    selected_length, sortFinset, Finset.length_sort, bSet_card]
  rfl
@[simp] theorem selectedC_length (q : Support k H (m+1)) :
    (selectedC q).length = q.1.1.2.2.1.val := by simp [selectedC]
@[simp] theorem selectedD_length (q : Support k H (m+1)) :
    (selectedD q).length = q.1.1.2.2.2.val := by simp [selectedD]

theorem quartetList_length (q : Support k H (m+1)) : (quartetList q).length = 4 := by
  simpa [quartetList, aCount, countTotal, Nat.add_assoc] using q.1.2

theorem quartetList_nodup (q : Support k H (m+1)) : (quartetList q).Nodup := by
  have hp := (selected_nodup q).map (@pTag_injective k H m)
  have hb := ((bSet q).sort_nodup (· ≤ ·)).map (@bTag_injective k H m)
  have hc := ((cSet q).sort_nodup (· ≤ ·)).map (@cTag_injective k H m)
  have hd := ((dSet q).sort_nodup (· ≤ ·)).map (@dTag_injective k H m)
  have hA : (selectedA q).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp, hb, ?_⟩
    simp [List.disjoint_left, pTag, bTag]
  have hCD : (selectedC q ++ selectedD q).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hc, hd, ?_⟩
    simp [selectedC, selectedD, List.disjoint_left, cTag, dTag]
  rw [quartetList, List.append_assoc]
  apply List.nodup_append.mpr
  refine ⟨hA, hCD, ?_⟩
  simp [selectedA, selectedC, selectedD, List.disjoint_left,
    pTag, bTag, cTag, dTag]

/-- The actual four taxa, in movable, stationary, C, D order. -/
def quartetEmbedding (q : Support k H (m+1)) (i : Fin 4) : Taxon k H m :=
  (quartetList q)[i.val]'(Nat.lt_of_lt_of_le i.isLt (le_of_eq (quartetList_length q).symm))

theorem quartetEmbedding_injective (q : Support k H (m+1)) :
    Function.Injective (quartetEmbedding q) := by
  intro i j hij
  apply Fin.ext
  exact (quartetList_nodup q).getElem_inj_iff.mp hij

theorem fourLabels_map (q : Support k H (m+1)) :
    fourLabels.map (quartetEmbedding q) = quartetList q := by
  apply List.ext_getElem
  · simp [fourLabels, quartetList_length]
  · intro i hi hj
    have hi4 : i < 4 := by simpa [fourLabels] using hi
    interval_cases i <;> simp [fourLabels, quartetEmbedding]

theorem fourSet_embedding (q : Support k H (m+1)) :
    fourSet (quartetEmbedding q) = (quartetList q).toFinset := by
  rw [← fourLabels_map]
  have hfour : fourLabels.toFinset = (Finset.univ : Finset (Fin 4)) := by decide
  simp [List.toFinset_map, hfour, fourSet]

@[simp] theorem pTag_mem_four (q : Support k H (m+1)) (i : Fin k) :
    pTag i ∈ fourSet (quartetEmbedding q) ↔ i ∈ pSet q := by
  simp [fourSet_embedding, quartetList, selectedA, selectedC, selectedD,
    pTag, bTag, cTag, dTag]
@[simp] theorem bTag_mem_four (q : Support k H (m+1)) (i : Fin H) :
    bTag i ∈ fourSet (quartetEmbedding q) ↔ i ∈ bSet q := by
  simp [fourSet_embedding, quartetList, selectedA, selectedC, selectedD,
    pTag, bTag, cTag, dTag]
@[simp] theorem cTag_mem_four (q : Support k H (m+1)) (i : Fin (m+1)) :
    cTag i ∈ fourSet (quartetEmbedding q) ↔ i ∈ cSet q := by
  simp [fourSet_embedding, quartetList, selectedA, selectedC, selectedD,
    pTag, bTag, cTag, dTag]
@[simp] theorem dTag_mem_four (q : Support k H (m+1)) (i : Fin (m+1)) :
    dTag i ∈ fourSet (quartetEmbedding q) ↔ i ∈ dSet q := by
  simp [fourSet_embedding, quartetList, selectedA, selectedC, selectedD,
    pTag, bTag, cTag, dTag]

theorem filter_finRange_sort {n : ℕ} (s : Finset (Fin n)) :
    (List.finRange n).filter (fun i => i ∈ s) = s.sort (· ≤ ·) := by
  have hsort : List.Pairwise (· < ·) ((List.finRange n).filter (fun i => i ∈ s)) :=
    (List.sortedLT_finRange n).pairwise.sublist (List.filter_sublist)
  exact hsort.eq_of_mem_iff (s.sortedLT_sort.pairwise) (by simp)

theorem fullA_filter (q : Support k H (m+1)) :
    (fullA k H m).filter (fun x => x ∈ fourSet (quartetEmbedding q)) = selectedA q := by
  simp [fullA, List.filter_map, Function.comp_def, filter_finRange_sort,
    selectedA, selectedList]
theorem fullC_filter (q : Support k H (m+1)) :
    (fullC k H m).filter (fun x => x ∈ fourSet (quartetEmbedding q)) = selectedC q := by
  simp [fullC, List.filter_map, Function.comp_def, filter_finRange_sort, selectedC]
theorem fullD_filter (q : Support k H (m+1)) :
    (fullD k H m).filter (fun x => x ∈ fourSet (quartetEmbedding q)) = selectedD q := by
  simp [fullD, List.filter_map, Function.comp_def, filter_finRange_sort, selectedD]

theorem selectedA_diagram (q : Support k H (m+1)) :
    (aLabels (aCount q)).map (quartetEmbedding q) = selectedA q := by
  rw [aLabels, List.map_take, fourLabels_map]
  rw [← selectedA_length q]
  simp [quartetList]

theorem selectedC_diagram (q : Support k H (m+1)) :
    (cLabels (aCount q) q.1.1.2.2.1).map (quartetEmbedding q) = selectedC q := by
  rw [cLabels, List.map_take, List.map_drop, fourLabels_map]
  rw [← selectedA_length q, ← selectedC_length q]
  simp [quartetList]

theorem quartetList_drop (q : Support k H (m+1)) :
    (quartetList q).drop ((aCount q).val + q.1.1.2.2.1.val) = selectedD q := by
  rw [← selectedA_length q, ← selectedC_length q]
  simp [quartetList, ← List.drop_drop]

theorem root_present_iff (q : Support k H (m+1)) :
    outgroupPresent q = true ↔ Fin.last m ∈ dSet q := by
  simp only [outgroupPresent, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, he⟩
    have hlast : j = Fin.last m := by apply Fin.ext; simp; omega
    simpa [hlast] using hj
  · intro h
    exact ⟨Fin.last m, h, by simp⟩

def retainedD (q : Support k H (m+1)) : List (Taxon k H m) :=
  (tailD k H m).filter (fun x => x ∈ fourSet (quartetEmbedding q))

theorem selectedD_split (q : Support k H (m+1)) :
    selectedD q = retainedD q ++
      (if outgroupPresent q then [rootTaxon k H m] else []) := by
  rw [← fullD_filter q, fullD_split, List.filter_append]
  change retainedD q ++ _ = _
  by_cases hr : outgroupPresent q = true
  · have hm := (root_present_iff q).mp hr
    simp [rootTaxon, hr, hm]
  · have hm : Fin.last m ∉ dSet q := by
      intro h
      exact hr ((root_present_iff q).mpr h)
    have hf : outgroupPresent q = false := by
      cases he : outgroupPresent q <;> simp_all
    simp [rootTaxon, hf, hm]

theorem retainedD_diagram (q : Support k H (m+1)) :
    (dLabels (aCount q) q.1.1.2.2.1 (outgroupPresent q)).map (quartetEmbedding q) =
      retainedD q := by
  rw [dLabels, List.map_take, List.map_drop, fourLabels_map, quartetList_drop]
  have hlen := quartetList_length q
  simp only [quartetList, List.length_append, selectedA_length, selectedC_length] at hlen
  rw [selectedD_split] at hlen ⊢
  cases hr : outgroupPresent q
  · simp [hr] at hlen ⊢
    have hn : 4-((aCount q).val+q.1.1.2.2.1.val) = (retainedD q).length := by omega
    simp [hn]
  · simp [hr] at hlen ⊢
    have hn : 3-((aCount q).val+q.1.1.2.2.1.val) = (retainedD q).length := by omega
    simp [hn]

/-- All three chart hypotheses are derived from the actual block selections. -/
theorem support_chart_lists (q : Support k H (m+1)) :
    (fullA k H m).filter (fun x => x ∈ fourSet (quartetEmbedding q)) =
      (aLabels (aCount q)).map (quartetEmbedding q) ∧
    (fullC k H m).filter (fun x => x ∈ fourSet (quartetEmbedding q)) =
      (cLabels (aCount q) q.1.1.2.2.1).map (quartetEmbedding q) ∧
    (tailD k H m).filter (fun x => x ∈ fourSet (quartetEmbedding q)) =
      (dLabels (aCount q) q.1.1.2.2.1 (outgroupPresent q)).map (quartetEmbedding q) := by
  exact ⟨(fullA_filter q).trans (selectedA_diagram q).symm,
    (fullC_filter q).trans (selectedC_diagram q).symm,
    (retainedD_diagram q).symm⟩

theorem position_embedding (q : Support k H (m+1)) (i : Fin k) (s : Fin 4)
    (hs : position q i = some s) : quartetEmbedding q s = pTag i := by
  obtain ⟨_, hvalue⟩ := List.getElem?_eq_some_iff.mp ((position_get q i s).mp hs)
  have hb := position_bound q i s hs
  have hget : (quartetList q)[s.val]? = some (pTag i) := by
    simp [quartetList, selectedA, List.getElem?_append, hb,
      List.getElem?_map, hvalue]
  have he : (quartetList q)[s.val]? = some (quartetEmbedding q s) := by
    simp [quartetEmbedding, quartetList_length, s.isLt]
  exact Option.some.inj (he.symm.trans hget)

theorem unselected_not_mem (q : Support k H (m+1)) (i : Fin k)
    (hi : position q i = none) : pTag i ∉ fourSet (quartetEmbedding q) := by
  simpa using (position_none q i).mp hi

end AstralRatio
