module
public import QuartetApprox.Context
public import QuartetApprox.Colours
@[expose] public section
namespace QuartetApprox

def mapRequest {α β} (f : α → β) (r : Request α) : Request β :=
  ⟨f r.close₁, f r.close₂, f r.far, r.weight⟩

@[simp] theorem queryColor_some (r : Request Nat) (o : Option Nat) :
    queryColor (mapRequest some r) o =
      match o with | none => .empty | some y => queryColor r y := by
  cases o <;> simp [queryColor, mapRequest]

@[simp] theorem tripleLoss_one {α} [DecidableEq α] (t : Tree α) (r : Request α) :
    tripleLoss t [r] = if summarize (queryColor r) t=.resolved 2 then 0 else r.weight := by
  have hf : (fun x => if x=r.close₁ then Fragment.one 0 else
      if x=r.close₂ then Fragment.one 1 else if x=r.far then Fragment.one 2 else Fragment.empty) =
      queryColor r := by funext x; rfl
  simpa only [tripleLoss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
    congrArg (fun f => if summarize f t=.resolved 2 then 0 else r.weight) hf

theorem count_finset_list (G : Finset Nat) (x : Nat) :
    G.toList.count x=if x∈G then 1 else 0 := by
  by_cases hx : x∈G
  · simpa [hx] using List.count_eq_one_of_mem G.nodup_toList (Finset.mem_toList.mpr hx)
  · simp [hx, List.count_eq_zero]

theorem count_marked (W : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (same : (labels W).Perm (none::G.toList.map some)) (x : Nat) :
    (labels (plug W below)).count x=(labels below).count x+(if x∈G then 1 else 0) := by
  have hz : (G.toList.map some).count (none : Option Nat)=0 :=
    List.count_eq_zero.mpr (by simp)
  have hh : (labels W).count none=1 := by
    simpa [List.count_cons, hz] using same.count_eq none
  have hs : (labels W).count (some x)=G.toList.count x := by
    simpa [List.count_cons,
      List.count_map_of_injective G.toList some (Option.some_injective Nat) x] using same.count_eq (some x)
  rw [count_plug, hh, hs, count_finset_list, one_mul]

/-- Three disjoint sources account for every occurrence of a query label. -/
theorem count_context_marked (C W : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels W).Perm (none::G.toList.map some)) (x : Nat) :
    (labels (plug C (plug W below))).count x =
      (labels below).count x+(if x∈G then 1 else 0)+(labels C).count (some x) := by
  rw [count_plug, hole, one_mul, count_marked W G below same]

/-- A group label cannot occur in either the fixed lower subtree or context. -/
theorem group_label_excluded (C W : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels W).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug W below))).Nodup) (x : Nat) (hx : x∈G) :
    x∉labels below ∧ some x∉labels C := by
  have hc := count_context_marked C W G below hole same x
  have hu := List.nodup_iff_count_le_one.mp unique x
  rw [ite_eq_left hx] at hc
  have hb : (labels below).count x=0 := by omega
  have hf : (labels C).count (some x)=0 := by omega
  exact ⟨List.count_eq_zero.mp hb, List.count_eq_zero.mp hf⟩

/-- Both fixed pieces inherit distinct labels from the complete assembled tree. -/
theorem fixed_pieces_nodup (C W : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels W).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug W below))).Nodup) :
    (labels below).Nodup ∧ (labels C).Nodup := by
  have hc := count_context_marked C W G below hole same
  have hu := List.nodup_iff_count_le_one.mp unique
  constructor
  · apply List.nodup_iff_count_le_one.mpr
    intro x
    have h := hc x
    have hbound := hu x
    omega
  · apply List.nodup_iff_count_le_one.mpr
    intro o
    cases o with
    | none => omega
    | some x =>
      have h := hc x
      have hbound := hu x
      omega

/-- A context containing no queried leaf passes the plugged summary unchanged. -/
theorem transparent_context (C : Tree (Option Nat)) (t : Tree Nat) (f : Nat → Fragment)
    (hole : (labels C).count none=1) (unique : (labels C).Nodup)
    (outside : ∀ y, some y∈labels C → f y=.empty) :
    summarize f (plug C t)=summarize f t := by
  let color := fun o : Option Nat => match o with | none => summarize f t | some y => f y
  have hnone : none∈labels C := List.count_pos_iff.mp (by rw [hole]; decide)
  calc
    _ = summarize color C := by
      unfold plug
      rw [substitution]
      apply congrArg (fun g => summarize g C)
      funext o
      cases o <;> rfl
    _ = _ := by
      apply summarize_unique_label C color unique none hnone
      intro o ho hne
      cases o with
      | none => exact False.elim (hne rfl)
      | some y => exact outside y ho

/-- A transparent context and a correctly translated marked query preserve
its exact weighted disagreement cost. -/
theorem request_through_context (C : Tree (Option Nat)) (W : Tree (Option Nat))
    (below : Tree Nat) (r : Request Nat) (q : Request (Option Nat))
    (hole : (labels C).count none=1) (unique : (labels C).Nodup)
    (outside : ∀ y, some y∈labels C → queryColor r y=.empty)
    (hloc : ∀ o∈labels W, queryColor q o=
      match o with | none => summarize (queryColor r) below | some y => queryColor r y)
    (weight : q.weight=r.weight) :
    tripleLoss (plug C (plug W below)) [r]=tripleLoss W [q] := by
  have hs : summarize (queryColor r) (plug C (plug W below))=summarize (queryColor q) W := by
    rw [transparent_context C (plug W below) (queryColor r) hole unique outside]
    unfold plug
    rw [substitution]
    apply summarize_congr_on_labels
    intro o ho
    cases o with
    | none => exact (hloc none ho).symm
    | some y => exact (hloc (some y) ho).symm
  simp only [tripleLoss_one, hs, weight]

theorem queryColor_empty_of (r : Request Nat) (P : Nat → Prop)
    (excluded : ¬P r.close₁ ∧ ¬P r.close₂ ∧ ¬P r.far) (x : Nat) (hx : P x) :
    queryColor r x=.empty := by
  have h1 : x≠r.close₁ := by intro h; subst x; exact excluded.1 hx
  have h2 : x≠r.close₂ := by intro h; subst x; exact excluded.2.1 hx
  have h3 : x≠r.far := by intro h; subst x; exact excluded.2.2 hx
  simp [queryColor, h1, h2, h3]

/-- Three query leaves in the owning group give the same request locally. -/
theorem all_group_request (C Wref : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels Wref).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug Wref below))).Nodup) (r : Request Nat)
    (h1 : r.close₁∈G) (h2 : r.close₂∈G) (h3 : r.far∈G) (W : Tree (Option Nat)) :
    tripleLoss (plug C (plug W below)) [r]=tripleLoss W [mapRequest some r] := by
  have hx1 := group_label_excluded C Wref G below hole same unique r.close₁ h1
  have hx2 := group_label_excluded C Wref G below hole same unique r.close₂ h2
  have hx3 := group_label_excluded C Wref G below hole same unique r.far h3
  have hnC := (fixed_pieces_nodup C Wref G below hole same unique).2
  have hb : summarize (queryColor r) below=.empty := by
    apply summarize_all_empty
    exact queryColor_empty_of r (fun x => x∈labels below) ⟨hx1.1,hx2.1,hx3.1⟩
  have hout : ∀ y, some y∈labels C → queryColor r y=.empty :=
    queryColor_empty_of r (fun y => some y∈labels C) ⟨hx1.2,hx2.2,hx3.2⟩
  apply request_through_context C W below r (mapRequest some r) hole hnC hout
  · intro o ho
    rw [queryColor_some]
    cases o with
    | none => exact hb.symm
    | some y => rfl
  · rfl

def missingMap (z x : Nat) : Option Nat := if x=z then none else some x

theorem queryColor_missing_none (r : Request Nat) (z : Nat) :
    queryColor (mapRequest (missingMap z) r) none=queryColor r z := by
  have hc (a : Nat) : (none : Option Nat)=missingMap z a ↔ z=a := by
    by_cases ha : a=z
    · subst a; simp [missingMap]
    · simp [missingMap, ha, Ne.symm ha]
  simp only [queryColor, mapRequest, hc]

theorem queryColor_missing_some (r : Request Nat) (z y : Nat) (hne : y≠z) :
    queryColor (mapRequest (missingMap z) r) (some y)=queryColor r y := by
  have hc (a : Nat) : (some y : Option Nat)=missingMap z a ↔ y=a := by
    by_cases ha : a=z
    · subst a; simp [missingMap, hne]
    · simp [missingMap, ha]
  simp only [queryColor, mapRequest, hc]

/-- A missing query leaf below the edge is represented by the local marker. -/
theorem missing_below_request (C Wref : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels Wref).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug Wref below))).Nodup) (r : Request Nat) (z : Nat)
    (hzG : z∉G) (hzbelow : z∈labels below)
    (others : ∀ a, a=r.close₁ ∨ a=r.close₂ ∨ a=r.far → a≠z → a∈G)
    (W : Tree (Option Nat)) (sameW : (labels W).Perm (none::G.toList.map some)) :
    tripleLoss (plug C (plug W below)) [r]=tripleLoss W [mapRequest (missingMap z) r] := by
  have hcounts := count_context_marked C Wref G below hole same z
  have hbound := List.nodup_iff_count_le_one.mp unique z
  have hpos := List.count_pos_iff.mpr hzbelow
  have hzC : some z∉labels C := by
    apply List.count_eq_zero.mp
    rw [ite_eq_right hzG] at hcounts
    omega
  have hkeyC (a : Nat) (ha : a=r.close₁ ∨ a=r.close₂ ∨ a=r.far) : some a∉labels C := by
    by_cases haz : a=z
    · subst a; exact hzC
    · exact (group_label_excluded C Wref G below hole same unique a (others a ha haz)).2
  have hout : ∀ y, some y∈labels C → queryColor r y=.empty :=
    queryColor_empty_of r (fun y => some y∈labels C)
      ⟨hkeyC _ (Or.inl rfl), hkeyC _ (Or.inr (Or.inl rfl)), hkeyC _ (Or.inr (Or.inr rfl))⟩
  have hn := fixed_pieces_nodup C Wref G below hole same unique
  have hb : summarize (queryColor r) below=queryColor r z := by
    apply summarize_unique_label below (queryColor r) hn.1 z hzbelow
    intro y hy hyz
    have hno (a : Nat) (ha : a=r.close₁ ∨ a=r.close₂ ∨ a=r.far) :
        ¬(a∈labels below ∧ a≠z) := by
      rintro ⟨hmem,hne⟩
      exact (group_label_excluded C Wref G below hole same unique a (others a ha hne)).1 hmem
    exact queryColor_empty_of r (fun a => a∈labels below ∧ a≠z)
      ⟨hno _ (Or.inl rfl), hno _ (Or.inr (Or.inl rfl)), hno _ (Or.inr (Or.inr rfl))⟩ y ⟨hy,hyz⟩
  apply request_through_context C W below r (mapRequest (missingMap z) r) hole hn.2 hout
  · intro o ho
    cases o with
    | none => rw [queryColor_missing_none, hb]
    | some y =>
      have hyz : y≠z := by
        intro hyz
        subst y
        have hm := sameW.mem_iff.mp ho
        simp [hzG] at hm
      exact queryColor_missing_some r z y hyz
  · rfl

def markerColor (z : Fragment) (f : Nat → Fragment) (o : Option Nat) : Fragment :=
  match o with | none => z | some y => f y

/-- With an empty lower marker, the active count is exactly the selected group size. -/
theorem pieces_empty_marker_length (W : Tree (Option Nat)) (G : Finset Nat) (f : Nat → Fragment)
    (same : (labels W).Perm (none::G.toList.map some)) :
    (pieces (markerColor .empty f) W).length=
      (G.filter (fun x => f x≠.empty)).card := by
  classical
  let color := markerColor .empty f
  let select := fun x : Nat => decide (f x≠.empty)
  have hcard : (G.toList.filter select).length=(G.filter (fun x => f x≠.empty)).card := by
    rw [← List.toFinset_card_of_nodup (G.nodup_toList.filter select)]
    congr 1
    ext x
    simp [select]
  have hsel : ∀ a : Nat, (if f a=.empty then (none : Option Fragment) else some (f a)).isSome=select a := by
    intro a
    by_cases ha : f a=.empty <;> simp [ha, select]
  have hp := (same.filterMap (fun x => if color x=.empty then none else some (color x))).length_eq
  rw [pieces_labels]
  change ((labels W).filterMap (fun x => if color x=.empty then none else some (color x))).length=_
  rw [hp]
  simp [color, markerColor, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  calc
    _ = (G.toList.filter select).length := by
      apply congrArg List.length
      apply congrArg (fun p => G.toList.filter p)
      funext a
      exact hsel a
    _ = _ := hcard

theorem summarize_plug (W : Tree (Option Nat)) (below : Tree Nat) (f : Nat → Fragment) :
    summarize f (plug W below)=
      summarize (markerColor (summarize f below) f) W := by
  unfold plug
  rw [substitution]
  apply congrArg (fun g => summarize g W)
  funext o
  cases o <;> rfl

theorem summary_plug_congr (C : Tree (Option Nat)) (s t : Tree Nat) (f : Nat → Fragment)
    (h : summarize f s=summarize f t) : summarize f (plug C s)=summarize f (plug C t) := by
  rw [summarize_plug, summarize_plug, h]

/-- Two group leaves and an empty marker have a shape-independent summary. -/
theorem empty_below_fixed (C W Wref : Tree (Option Nat)) (G : Finset Nat)
    (below : Tree Nat) (r : Request Nat)
    (sameW : (labels W).Perm (none::G.toList.map some))
    (sameRef : (labels Wref).Perm (none::G.toList.map some))
    (few : (G.filter (fun x => queryColor r x≠.empty)).card≤2)
    (empty : summarize (queryColor r) below=.empty) :
    tripleLoss (plug C (plug W below)) [r]=tripleLoss (plug C (plug Wref below)) [r] := by
  have hs : summarize (queryColor r) (plug W below)=summarize (queryColor r) (plug Wref below) := by
    rw [summarize_plug, summarize_plug, empty]
    apply local_summary_invariant
    · exact sameW.trans sameRef.symm
    · rw [pieces_empty_marker_length W G (queryColor r) sameW]
      exact few
  have hg := summary_plug_congr C (plug W below) (plug Wref below) (queryColor r) hs
  simp only [tripleLoss_one, hg]

theorem queryColor_nonempty_iff (r : Request Nat) (x : Nat) :
    queryColor r x≠.empty ↔ x∈({r.close₁,r.close₂,r.far} : Finset Nat) := by
  by_cases h1 : x=r.close₁ <;> by_cases h2 : x=r.close₂ <;> by_cases h3 : x=r.far <;>
    simp_all [queryColor]

/-- If any query label is absent from the group, at most two are active there. -/
theorem missing_group_small (r : Request Nat) (G : Finset Nat) (z : Nat)
    (hz : z=r.close₁ ∨ z=r.close₂ ∨ z=r.far) (missing : z∉G) :
    (G.filter (fun x => queryColor r x≠.empty)).card≤2 := by
  let S : Finset Nat := {r.close₁,r.close₂,r.far}
  have hS : S.card≤3 := by
    have h1 := Finset.card_insert_le r.close₁ ({r.close₂,r.far} : Finset Nat)
    have h2 := Finset.card_insert_le r.close₂ ({r.far} : Finset Nat)
    simp only [Finset.card_singleton] at h2
    dsimp [S]
    omega
  have hzS : z∈S := by simpa [S] using hz
  have hsub : G.filter (fun x => queryColor r x≠.empty) ⊆ S.erase z := by
    intro x hx
    have hh := Finset.mem_filter.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨?_, (queryColor_nonempty_iff r x).mp hh.2⟩
    intro h
    subst x
    exact missing hh.1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hzS] at hc
  omega

/-- A query with at most one group leaf is independent of all local choices. -/
theorem small_group_fixed (C W Wref : Tree (Option Nat)) (G : Finset Nat)
    (below : Tree Nat) (r : Request Nat)
    (sameW : (labels W).Perm (none::G.toList.map some))
    (sameRef : (labels Wref).Perm (none::G.toList.map some))
    (few : (G.filter (fun x => queryColor r x≠.empty)).card≤1) :
    tripleLoss (plug C (plug W below)) [r]=tripleLoss (plug C (plug Wref below)) [r] := by
  have hs : summarize (queryColor r) (plug W below)=summarize (queryColor r) (plug Wref below) := by
    rw [summarize_plug, summarize_plug]
    apply local_summary_invariant
    · exact sameW.trans sameRef.symm
    · let z := summarize (queryColor r) below
      have hcolor : markerColor z (queryColor r)=
          (fun o => match o with | none => z | some y => queryColor r y) := by
        funext o
        cases o <;> rfl
      exact (congrArg (fun g => (pieces g W).length) hcolor).trans_le
        (local_active_bound W G (queryColor r) z sameW few)
  have hg := summary_plug_congr C (plug W below) (plug Wref below) (queryColor r) hs
  simp only [tripleLoss_one, hg]

/-- A missing query leaf outside the lower subtree leaves only a fixed loss. -/
theorem missing_outside_request (C Wref : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels Wref).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug Wref below))).Nodup) (r : Request Nat) (z : Nat)
    (hz : z=r.close₁ ∨ z=r.close₂ ∨ z=r.far) (hzG : z∉G) (hzbelow : z∉labels below)
    (others : ∀ a, a=r.close₁ ∨ a=r.close₂ ∨ a=r.far → a≠z → a∈G)
    (W : Tree (Option Nat)) (sameW : (labels W).Perm (none::G.toList.map some)) :
    tripleLoss (plug C (plug W below)) [r]=tripleLoss (plug C (plug Wref below)) [r] := by
  have hkey (a : Nat) (ha : a=r.close₁ ∨ a=r.close₂ ∨ a=r.far) : a∉labels below := by
    by_cases haz : a=z
    · subst a; exact hzbelow
    · exact (group_label_excluded C Wref G below hole same unique a (others a ha haz)).1
  have hb : summarize (queryColor r) below=.empty := by
    apply summarize_all_empty
    exact queryColor_empty_of r (fun y => y∈labels below)
      ⟨hkey _ (Or.inl rfl), hkey _ (Or.inr (Or.inl rfl)), hkey _ (Or.inr (Or.inr rfl))⟩
  exact empty_below_fixed C W Wref G below r sameW same (missing_group_small r G z hz hzG) hb

/-- A two-leaf owning group gives either one marked request or a fixed term. -/
theorem route_with_missing (C Wref : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels Wref).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug Wref below))).Nodup) (r : Request Nat) (z : Nat)
    (hz : z=r.close₁ ∨ z=r.close₂ ∨ z=r.far) (hzG : z∉G)
    (others : ∀ a, a=r.close₁ ∨ a=r.close₂ ∨ a=r.far → a≠z → a∈G) :
    ∃ (fixed : Nat) (queries : List (Request (Option Nat))), ∀ W : Tree (Option Nat),
      (labels W).Perm (none::G.toList.map some) →
      tripleLoss (plug C (plug W below)) [r]=fixed+tripleLoss W queries := by
  by_cases hzbelow : z∈labels below
  · refine ⟨0, [mapRequest (missingMap z) r], ?_⟩
    intro W hW
    simpa using missing_below_request C Wref G below hole same unique r z hzG hzbelow others W hW
  · refine ⟨tripleLoss (plug C (plug Wref below)) [r], [], ?_⟩
    intro W hW
    simpa [tripleLoss] using missing_outside_request C Wref G below hole same unique r z hz hzG hzbelow others W hW

/-- Every weighted query through one marked edge is a fixed term plus a local
weighted rooted-triplet objective. -/
theorem marked_context_route (C Wref : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels Wref).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug Wref below))).Nodup) (r : Request Nat) :
    ∃ (fixed : Nat) (queries : List (Request (Option Nat))), ∀ W : Tree (Option Nat),
      (labels W).Perm (none::G.toList.map some) →
      tripleLoss (plug C (plug W below)) [r]=fixed+tripleLoss W queries := by
  classical
  have hfilter : G.filter (fun x => queryColor r x≠.empty) =
      ({r.close₁,r.close₂,r.far} : Finset Nat).filter (fun x => x∈G) := by
    ext x
    simp [queryColor_nonempty_iff, and_comm]
  have fixed : (G.filter (fun x => queryColor r x≠.empty)).card≤1 →
      ∃ (fixed : Nat) (queries : List (Request (Option Nat))), ∀ W : Tree (Option Nat),
      (labels W).Perm (none::G.toList.map some) →
      tripleLoss (plug C (plug W below)) [r]=fixed+tripleLoss W queries := by
    intro few
    refine ⟨tripleLoss (plug C (plug Wref below)) [r], [], ?_⟩
    intro W hW
    simpa [tripleLoss] using small_group_fixed C W Wref G below r hW same few
  by_cases h1 : r.close₁∈G
  · by_cases h2 : r.close₂∈G
    · by_cases h3 : r.far∈G
      · refine ⟨0, [mapRequest some r], ?_⟩
        intro W hW
        simpa using all_group_request C Wref G below hole same unique r h1 h2 h3 W
      · apply route_with_missing C Wref G below hole same unique r r.far
          (Or.inr (Or.inr rfl)) h3
        intro a ha hne
        rcases ha with rfl | rfl | rfl <;> simp_all
    · by_cases h3 : r.far∈G
      · apply route_with_missing C Wref G below hole same unique r r.close₂
          (Or.inr (Or.inl rfl)) h2
        intro a ha hne
        rcases ha with rfl | rfl | rfl <;> simp_all
      · apply fixed
        rw [hfilter]
        simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, h3]
  · by_cases h2 : r.close₂∈G
    · by_cases h3 : r.far∈G
      · apply route_with_missing C Wref G below hole same unique r r.close₁ (Or.inl rfl) h1
        intro a ha hne
        rcases ha with rfl | rfl | rfl <;> simp_all
      · apply fixed
        rw [hfilter]
        simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, h3]
    · apply fixed
      rw [hfilter]
      by_cases h3 : r.far∈G <;> simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, h3]

end QuartetApprox
