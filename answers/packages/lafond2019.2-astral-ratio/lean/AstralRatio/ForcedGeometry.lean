module

public import AstralRatio.SupportCharts
public import AstralRatio.Forced
public import AstralRatio.Construction

@[expose] public section

namespace AstralRatio

open AstralHierarchy

variable {k H m : ℕ}

/-- Sorting the selected two movable taxa is proved from the actual order. -/
theorem pair_sort_of_lt {n : ℕ} (i j : Fin n) (hij : i<j) :
    ({i,j} : Finset (Fin n)).sort (· ≤ ·)=[i,j] := by
  rw [Finset.sort_insert (· ≤ ·)
    (by intro b hb; have he : b=j := Finset.mem_singleton.mp hb; subst b; exact le_of_lt hij)
    (by simpa using ne_of_lt hij)]
  simp

theorem single_quartetList (i : Fin k) (z : ForcedSingle H (m+1)) :
    quartetList (singleSupport i z)=[pTag i,bTag z.1,cTag z.2.1,dTag z.2.2] := by
  simp [quartetList,selectedA,selectedC,selectedD,selectedList,
    singleSupport,singletonPick,pSet,bSet,cSet,dSet]

theorem single_quartetEmbedding (i : Fin k) (z : ForcedSingle H (m+1)) :
    quartetEmbedding (singleSupport i z)=![pTag i,bTag z.1,cTag z.2.1,dTag z.2.2] := by
  funext s
  fin_cases s <;> simp [quartetEmbedding,single_quartetList]

theorem double_quartetList_lt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hij : i < z.1.1) :
    quartetList (doubleSupport (H:=H) i z)=
      [pTag i,pTag z.1.1,cTag z.2.1,dTag z.2.2] := by
  simp [quartetList,selectedA,selectedC,selectedD,selectedList,
    doubleSupport,pairPick,emptyPick,singletonPick,pSet,bSet,cSet,dSet,
    pair_sort_of_lt i z.1.1 hij]

theorem double_quartetList_gt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hji : z.1.1 < i) :
    quartetList (doubleSupport (H:=H) i z)=
      [pTag z.1.1,pTag i,cTag z.2.1,dTag z.2.2] := by
  have he : ({i,z.1.1} : Finset (Fin k))={z.1.1,i} := by
    ext a
    simp [or_comm]
  simp [quartetList,selectedA,selectedC,selectedD,selectedList,
    doubleSupport,pairPick,emptyPick,singletonPick,pSet,bSet,cSet,dSet,
    he,pair_sort_of_lt z.1.1 i hji]

theorem double_quartetEmbedding_lt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hij : i < z.1.1) :
    quartetEmbedding (doubleSupport (H:=H) i z)=
      ![pTag i,pTag z.1.1,cTag z.2.1,dTag z.2.2] := by
  funext s
  fin_cases s <;> simp [quartetEmbedding,double_quartetList_lt i z hij]

theorem double_quartetEmbedding_gt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hji : z.1.1 < i) :
    quartetEmbedding (doubleSupport (H:=H) i z)=
      ![pTag z.1.1,pTag i,cTag z.2.1,dTag z.2.2] := by
  funext s
  fin_cases s <;> simp [quartetEmbedding,double_quartetList_gt i z hji]

@[simp] theorem single_truth (i : Fin k) (z : ForcedSingle H (m+1)) :
    truth (singleSupport i z)=0 := by
  simpa [truth,aCount,singleSupport] using
    central_truth_chart (outgroupPresent (singleSupport i z))

@[simp] theorem double_truth (i : Fin k) (z : ForcedDouble k (m+1) i) :
    truth (doubleSupport (H:=H) i z)=0 := by
  simpa [truth,aCount,doubleSupport] using
    central_truth_chart (outgroupPresent (doubleSupport (H:=H) i z))

theorem single_position (i : Fin k) (z : ForcedSingle H (m+1)) :
    position (singleSupport i z) i=some 0 := by
  apply (position_get (singleSupport i z) i 0).mpr
  simp [selectedList,pSet,singleSupport,singletonPick]

theorem double_position_lt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hij : i < z.1.1) : position (doubleSupport (H:=H) i z) i=some 0 := by
  apply (position_get (doubleSupport (H:=H) i z) i 0).mpr
  simp [selectedList,pSet,doubleSupport,pairPick,pair_sort_of_lt i z.1.1 hij]

theorem double_position_gt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hji : z.1.1 < i) : position (doubleSupport (H:=H) i z) i=some 1 := by
  have he : ({i,z.1.1} : Finset (Fin k))={z.1.1,i} := by
    ext a
    simp [or_comm]
  apply (position_get (doubleSupport (H:=H) i z) i 1).mpr
  simp [selectedList,pSet,doubleSupport,pairPick,he,pair_sort_of_lt z.1.1 i hji]

theorem single_ballot (i : Fin k) (z : ForcedSingle H (m+1)) :
    ballot (singleSupport i z) i=1 := by
  simp only [ballot,single_position]
  simpa [aCount,singleSupport] using
    central_mover_chart (outgroupPresent (singleSupport i z)) 0 (by decide)

theorem double_ballot_lt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hij : i < z.1.1) : ballot (doubleSupport (H:=H) i z) i=1 := by
  simp only [ballot,double_position_lt i z hij]
  simpa [aCount,doubleSupport] using
    central_mover_chart (outgroupPresent (doubleSupport (H:=H) i z)) 0 (by decide)

theorem double_ballot_gt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hji : z.1.1 < i) : ballot (doubleSupport (H:=H) i z) i=2 := by
  simp only [ballot,double_position_gt i z hji]
  simpa [aCount,doubleSupport] using
    central_mover_chart (outgroupPresent (doubleSupport (H:=H) i z)) 1 (by decide)

section DisplayPermutations
variable {α : Type*} [DecidableEq α]

theorem displays_swap_right {t : AstralHierarchy.Tree α} {a b c d : α}
    (h : Displays t a b c d) : Displays t a b d c := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS,?_⟩
  rcases h with h | h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
  · exact Or.inr ⟨h.2.1,h.1,h.2.2.1,h.2.2.2⟩

theorem displays_swap_pairs {t : AstralHierarchy.Tree α} {a b c d : α}
    (h : Displays t a b c d) : Displays t c d a b := by
  obtain ⟨S,hS,h⟩ := h
  exact ⟨S,hS,h.elim Or.inr Or.inl⟩

theorem stateOn_zero_iff (t : AstralHierarchy.Tree α) (f : Fin 4 → α) :
    stateOn (some t) f=0 ↔ Displays t (f 0) (f 1) (f 2) (f 3) := by
  classical
  change (if Displays t (f 0) (f 1) (f 2) (f 3) then (0 : Fin 4) else
    if Displays t (f 0) (f 2) (f 1) (f 3) then 1 else
    if Displays t (f 0) (f 3) (f 1) (f 2) then 2 else 3)=0 ↔ _
  split_ifs <;> simp_all

theorem stateOn_of_display_one (t : AstralHierarchy.Tree α) (ht : Valid t) (f : Fin 4 → α)
    (h : Displays t (f 0) (f 2) (f 1) (f 3)) : stateOn (some t) f=1 := by
  classical
  have hn : ¬Displays t (f 0) (f 1) (f 2) (f 3) := by
    intro h₀
    exact displays_exclusive t ht h₀ h
  change (if Displays t (f 0) (f 1) (f 2) (f 3) then (0 : Fin 4) else
    if Displays t (f 0) (f 2) (f 1) (f 3) then 1 else
    if Displays t (f 0) (f 3) (f 1) (f 2) then 2 else 3)=1
  simp [hn,h]

theorem stateOn_of_display_two (t : AstralHierarchy.Tree α) (ht : Valid t) (f : Fin 4 → α)
    (h : Displays t (f 0) (f 3) (f 1) (f 2)) : stateOn (some t) f=2 := by
  classical
  have hn₀ : ¬Displays t (f 0) (f 1) (f 2) (f 3) := by
    intro h₀
    exact displays_exclusive t ht (displays_swap_right h₀) h
  have hn₁ : ¬Displays t (f 0) (f 2) (f 1) (f 3) := by
    intro h₁
    exact displays_exclusive t ht (displays_swap_right h₁) (displays_swap_right h)
  change (if Displays t (f 0) (f 1) (f 2) (f 3) then (0 : Fin 4) else
    if Displays t (f 0) (f 2) (f 1) (f 3) then 1 else
    if Displays t (f 0) (f 3) (f 1) (f 2) then 2 else 3)=2
  simp [hn₀,hn₁,h]
end DisplayPermutations

@[simp] theorem cTag_mem_fullC (c : Fin (m+1)) :
    cTag (k:=k) (H:=H) c ∈ (fullC k H m).toFinset := by
  simp [fullC,cTag]
@[simp] theorem pTag_not_mem_fullC (i : Fin k) :
    pTag (H:=H) (m:=m) i ∉ (fullC k H m).toFinset := by
  simp [fullC,pTag,cTag]
@[simp] theorem bTag_not_mem_fullC (b : Fin H) :
    bTag (k:=k) (m:=m) b ∉ (fullC k H m).toFinset := by
  simp [fullC,bTag,cTag]
@[simp] theorem dTag_not_mem_fullC (d : Fin (m+1)) :
    dTag (k:=k) (H:=H) d ∉ (fullC k H m).toFinset := by
  simp [fullC,dTag,cTag]

theorem forced_single_state (i : Fin k) (z : ForcedSingle H (m+1))
    (candidate : AstralHierarchy.Tree (Taxon k H m)) (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate) :
    stateOn (some candidate) (quartetEmbedding (singleSupport i z))=1 := by
  have hd := crossing_displays candidate (fullC k H m).toFinset
    (pTag i) (bTag z.1) (cTag z.2.1) (dTag z.2.2) hcut
    (cTag_mem_fullC z.2.1) (by simp [bTag,pTag]) (by simp [dTag,pTag])
    (bTag_not_mem_fullC z.1) (dTag_not_mem_fullC z.2.2)
  apply stateOn_of_display_one candidate ht
  simpa [single_quartetEmbedding] using hd

theorem forced_double_state_lt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hij : i < z.1.1) (candidate : AstralHierarchy.Tree (Taxon k H m)) (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate) :
    stateOn (some candidate) (quartetEmbedding (doubleSupport (H:=H) i z))=1 := by
  have hd := crossing_displays candidate (fullC k H m).toFinset
    (pTag i) (pTag z.1.1) (cTag z.2.1) (dTag z.2.2) hcut
    (cTag_mem_fullC z.2.1) (by simpa [pTag] using z.1.2) (by simp [dTag,pTag])
    (pTag_not_mem_fullC z.1.1) (dTag_not_mem_fullC z.2.2)
  apply stateOn_of_display_one candidate ht
  simpa [double_quartetEmbedding_lt i z hij] using hd

theorem forced_double_state_gt (i : Fin k) (z : ForcedDouble k (m+1) i)
    (hji : z.1.1 < i) (candidate : AstralHierarchy.Tree (Taxon k H m)) (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate) :
    stateOn (some candidate) (quartetEmbedding (doubleSupport (H:=H) i z))=2 := by
  have hd := crossing_displays candidate (fullC k H m).toFinset
    (pTag i) (pTag z.1.1) (cTag z.2.1) (dTag z.2.2) hcut
    (cTag_mem_fullC z.2.1) (by simpa [pTag] using z.1.2) (by simp [dTag,pTag])
    (pTag_not_mem_fullC z.1.1) (dTag_not_mem_fullC z.2.2)
  apply stateOn_of_display_two candidate ht
  simpa [double_quartetEmbedding_gt i z hji] using displays_swap_pairs hd

theorem forced_single_diff (i : Fin k) (z : ForcedSingle H (m+1))
    (candidate : AstralHierarchy.Tree (Taxon k H m)) (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate) :
    stateOn (some candidate) (quartetEmbedding (singleSupport i z))≠truth (singleSupport i z) := by
  rw [forced_single_state i z candidate ht hcut,single_truth]
  decide

theorem forced_double_diff (i : Fin k) (z : ForcedDouble k (m+1) i)
    (candidate : AstralHierarchy.Tree (Taxon k H m)) (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate) :
    stateOn (some candidate) (quartetEmbedding (doubleSupport (H:=H) i z))≠
      truth (doubleSupport (H:=H) i z) := by
  rcases lt_or_gt_of_ne (Ne.symm z.1.2) with hij | hji
  · rw [forced_double_state_lt i z hij candidate ht hcut,double_truth]
    decide
  · rw [forced_double_state_gt i z hji candidate ht hcut,double_truth]
    decide

/-- Actual candidates with the crossing cluster have the precise minority ballot,
    not merely an assumed disagreement count. -/
theorem forced_state_matches (i : Fin k) (candidate : AstralHierarchy.Tree (Taxon k H m))
    (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate)
    (q : Support k H (m+1)) (hq : q ∈ forcedSingles i ∪ forcedDoubles i) :
    stateOn (some candidate) (quartetEmbedding q)=ballot q i := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    rw [forced_single_state i z candidate ht hcut,single_ballot]
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    rcases lt_or_gt_of_ne (Ne.symm z.1.2) with hij | hji
    · rw [forced_double_state_lt i z hij candidate ht hcut,double_ballot_lt i z hij]
    · rw [forced_double_state_gt i z hji candidate ht hcut,double_ballot_gt i z hji]

theorem forced_state_diff (i : Fin k) (candidate : AstralHierarchy.Tree (Taxon k H m))
    (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate)
    (q : Support k H (m+1)) (hq : q ∈ forcedSingles i ∪ forcedDoubles i) :
    stateOn (some candidate) (quartetEmbedding q)≠truth q := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact forced_single_diff i z candidate ht hcut
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact forced_double_diff i z candidate ht hcut

/-- An additional support used to exclude every non-first crossing cluster from
    equality in the restricted score bound. All three P taxa are literal. -/
def triplePick {n : ℕ} (i₀ i y : Fin n)
    (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i) : Pick n 3 :=
  ⟨{i₀,i,y}, by simp [hi,hy₀,hyi,Ne.symm hi,Ne.symm hy₀,Ne.symm hyi]⟩

def extraSupport (i₀ i y : Fin k) (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i)
    (c : Fin (m+1)) : Support k H (m+1) :=
  ⟨⟨(3,0,1,0),by decide⟩,triplePick i₀ i y hi hy₀ hyi,
    emptyPick H,singletonPick c,emptyPick (m+1)⟩

@[simp] theorem extra_truth (i₀ i y : Fin k) (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i)
    (c : Fin (m+1)) : truth (extraSupport (H:=H) i₀ i y hi hy₀ hyi c)=2 := by
  have hc : rawState (smallCentral 3 1 false)=2 := by decide
  simpa [truth,aCount,extraSupport,outgroupPresent,dSet,emptyPick] using hc

theorem extra_not_forced (i₀ i y : Fin k) (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i)
    (c : Fin (m+1)) (j : Fin k) :
    extraSupport (H:=H) i₀ i y hi hy₀ hyi c ∉ forcedSingles j ∪ forcedDoubles j := by
  intro h
  have ha := ((mem_forced_iff j _).mp h).2.1
  norm_num [aCount,extraSupport] at ha

theorem extra_embedding_C (i₀ i y : Fin k) (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i)
    (c : Fin (m+1)) :
    quartetEmbedding (extraSupport (H:=H) i₀ i y hi hy₀ hyi c) 3=cTag c := by
  have h := selectedC_diagram (extraSupport (H:=H) i₀ i y hi hy₀ hyi c)
  simpa [aCount,extraSupport,selectedC,cSet,singletonPick,cLabels,fourLabels] using h

theorem extra_embedding_P (i₀ i y : Fin k) (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i)
    (c : Fin (m+1)) (s : Fin 4) (hs : s.val<3) :
    ∃ j, quartetEmbedding (extraSupport (H:=H) i₀ i y hi hy₀ hyi c) s=pTag j := by
  let q := extraSupport (H:=H) i₀ i y hi hy₀ hyi c
  obtain ⟨j,hj⟩ := position_surjective q s (by simpa [q,extraSupport] using hs)
  exact ⟨j,position_embedding q j s hj⟩

theorem embedding_ne_at_position (q : Support k H (m+1)) (i : Fin k)
    (s t : Fin 4) (hs : position q i=some s) (hts : t≠s) :
    quartetEmbedding q t≠pTag i := by
  intro he
  have hh := position_embedding q i s hs
  exact hts (quartetEmbedding_injective q (he.trans hh.symm))

theorem extra_embedding_outside (i₀ i y : Fin k)
    (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i) (c : Fin (m+1))
    (s : Fin 4) (hs : s.val<3)
    (hne : quartetEmbedding (extraSupport (H:=H) i₀ i y hi hy₀ hyi c) s≠pTag i) :
    quartetEmbedding (extraSupport (H:=H) i₀ i y hi hy₀ hyi c) s ∉
      insert (pTag i) (fullC k H m).toFinset := by
  obtain ⟨j, hj⟩ := extra_embedding_P (H := H) i₀ i y hi hy₀ hyi c s hs
  rw [hj] at hne ⊢
  intro h
  exact (Finset.mem_insert.mp h).elim hne (pTag_not_mem_fullC j)

theorem extra_mover_position (i₀ i y : Fin k)
    (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i) (c : Fin (m+1)) (h₀ : i₀.val=0) :
    ∃ s : Fin 4, position (extraSupport (H:=H) i₀ i y hi hy₀ hyi c) i=some s ∧
      (s=1 ∨ s=2) := by
  let q := extraSupport (H:=H) i₀ i y hi hy₀ hyi c
  have hiq : i∈pSet q := by simp [q,extraSupport,triplePick,pSet]
  have h₀q : i₀∈pSet q := by simp [q,extraSupport,triplePick,pSet]
  have hfirst := position_first q i₀ h₀ h₀q
  cases hs : position q i with
  | none => exact False.elim (((position_none q i).mp hs) hiq)
  | some s =>
    refine ⟨s,rfl,?_⟩
    have hb : s.val<3 := by simpa [q,extraSupport] using position_bound q i s hs
    have hn : s≠0 := by
      intro he
      subst s
      exact hi (position_injective q i i₀ 0 hs hfirst)
    fin_cases s <;> simp_all

/-- A non-first crossing cluster forces an additional actual quartet discrepancy
    outside both families charged by the general restricted lower bound. -/
theorem extra_forced_diff (i₀ i y : Fin k)
    (hi : i≠i₀) (hy₀ : y≠i₀) (hyi : y≠i) (c : Fin (m+1)) (h₀ : i₀.val=0)
    (candidate : AstralHierarchy.Tree (Taxon k H m)) (ht : Valid candidate)
    (hcut : insert (pTag i) (fullC k H m).toFinset ∈ clusters candidate) :
    stateOn (some candidate) (quartetEmbedding (extraSupport (H:=H) i₀ i y hi hy₀ hyi c))≠
      truth (extraSupport (H:=H) i₀ i y hi hy₀ hyi c) := by
  let q := extraSupport (H:=H) i₀ i y hi hy₀ hyi c
  have hc : quartetEmbedding q 3 ∈ insert (pTag i) (fullC k H m).toFinset := by
    rw [extra_embedding_C]
    exact Finset.mem_insert_of_mem (cTag_mem_fullC c)
  obtain ⟨s,hs,hsplit⟩ := extra_mover_position (H:=H) i₀ i y hi hy₀ hyi c h₀
  rcases hsplit with he | he
  · subst s
    have hm : quartetEmbedding q 1∈insert (pTag i) (fullC k H m).toFinset := by
      rw [position_embedding q i 1 hs]
      exact Finset.mem_insert_self _ _
    have hzero := extra_embedding_outside i₀ i y hi hy₀ hyi c 0 (by decide)
      (embedding_ne_at_position q i 1 0 hs (by decide))
    have htwo := extra_embedding_outside i₀ i y hi hy₀ hyi c 2 (by decide)
      (embedding_ne_at_position q i 1 2 hs (by decide))
    have hd : Displays candidate (quartetEmbedding q 0) (quartetEmbedding q 2)
        (quartetEmbedding q 1) (quartetEmbedding q 3) :=
      ⟨insert (pTag i) (fullC k H m).toFinset,hcut,Or.inr ⟨hm,hc,hzero,htwo⟩⟩
    have hstate := stateOn_of_display_one candidate ht (quartetEmbedding q) hd
    change stateOn (some candidate) (quartetEmbedding q)≠truth q
    rw [hstate]
    simpa [q] using (show (1 : Fin 4)≠2 by decide)
  · subst s
    have hm : quartetEmbedding q 2∈insert (pTag i) (fullC k H m).toFinset := by
      rw [position_embedding q i 2 hs]
      exact Finset.mem_insert_self _ _
    have hzero := extra_embedding_outside i₀ i y hi hy₀ hyi c 0 (by decide)
      (embedding_ne_at_position q i 2 0 hs (by decide))
    have hone := extra_embedding_outside i₀ i y hi hy₀ hyi c 1 (by decide)
      (embedding_ne_at_position q i 2 1 hs (by decide))
    have hd : Displays candidate (quartetEmbedding q 0) (quartetEmbedding q 1)
        (quartetEmbedding q 2) (quartetEmbedding q 3) :=
      ⟨insert (pTag i) (fullC k H m).toFinset,hcut,Or.inr ⟨hm,hc,hzero,hone⟩⟩
    have hstate := (stateOn_zero_iff candidate (quartetEmbedding q)).mpr hd
    change stateOn (some candidate) (quartetEmbedding q)≠truth q
    rw [hstate]
    simpa [q] using (show (0 : Fin 4)≠2 by decide)

end AstralRatio
