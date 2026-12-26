module
public import QuartetApprox.Geometry
public import QuartetApprox.Trees
@[expose] public section
namespace QuartetApprox

/-- Selected fragments are read in the depth-first leaf order. -/
theorem pieces_labels {α} (f : α → Fragment) (t : Tree α) :
    pieces f t = (labels t).filterMap (fun x => if f x=.empty then none else some (f x)) := by
  induction t with
  | tip x => by_cases h : f x=.empty <;> simp [pieces, labels, h]
  | fork a b ha hb => simp [pieces, labels, ha, hb]

theorem pieces_perm {α β} (a : Tree α) (b : Tree β) (f : α → Fragment)
    (g : β → Fragment) (h : ((labels a).map f).Perm ((labels b).map g)) :
    (pieces f a).Perm (pieces g b) := by
  simpa [pieces_labels, List.filterMap_map] using
    h.filterMap (fun x => if x=.empty then none else some x)

/-- A query with at most two active fragments is independent of the local shape. -/
theorem local_summary_invariant {α} (a b : Tree α) (f : α → Fragment)
    (same : (labels a).Perm (labels b)) (few : (pieces f a).length≤2) :
    summarize f a = summarize f b := by
  exact edge_stability a b f f (pieces_perm a b f f (same.map f)) few

@[simp] theorem summarize_option (f : Nat → Fragment) (below : Tree Nat) (o : Option Nat) :
    summarize f (match o with | none => below | some y => .tip y) =
      match o with | none => summarize f below | some y => f y := by
  cases o <;> rfl

theorem apply_getD (f : Nat → Fragment) (x : Nat) (o : Option Nat) :
    f (o.getD x) = (match o with | none => f x | some y => f y) := by
  cases o <;> rfl

theorem summarize_option_fn (f : Nat → Fragment) (below : Tree Nat) :
    (fun o : Option Nat => summarize f (match o with | none => below | some y => .tip y)) =
      (fun o => match o with | none => summarize f below | some y => f y) := by
  funext o
  cases o <;> rfl

/-- Local summary agreement is preserved by installation on the backbone. -/
theorem install_summary_congr (B : Tree Nat)
    (U V : Finset Nat → Tree (Option Nat)) (f : Nat → Fragment)
    (h : ∀ e∈edgeNames B, ∀ z : Fragment,
      summarize (fun x => match x with | none => z | some y => f y) (U e) =
      summarize (fun x => match x with | none => z | some y => f y) (V e)) :
    summarize f (install U B) = summarize f (install V B) := by
  induction B with
  | tip x =>
    simpa [install, substitution, Function.comp_def, summarize, apply_getD] using
      h {x} (by simp [edgeNames]) (f x)
  | fork a b ha hb =>
    have hla : summarize f (install U a) = summarize f (install V a) := by
      apply ha
      intro e he z
      exact h e (List.mem_cons_of_mem _ (List.mem_append_left _ he)) z
    have hlb : summarize f (install U b) = summarize f (install V b) := by
      apply hb
      intro e he z
      exact h e (List.mem_cons_of_mem _ (List.mem_append_right _ he)) z
    simp only [install, substitution, Function.comp_def]
    let z := combine (summarize f (install V a)) (summarize f (install V b))
    let color := fun x : Option Nat => match x with | none => z | some y => f y
    have hu : (fun x : Option Nat => summarize f
        (match x with | none => .fork (install U a) (install U b) | some y => .tip y)) = color := by
      funext x
      cases x <;> simp [color, z, summarize, hla, hlb]
    have hv : (fun x : Option Nat => summarize f
        (match x with | none => .fork (install V a) (install V b) | some y => .tip y)) = color := by
      funext x
      cases x <;> rfl
    exact (congrArg (fun g => summarize g (U (clade (.fork a b)))) hu).trans
      ((h _ (by simp [edgeNames]) z).trans
        (congrArg (fun g => summarize g (V (clade (.fork a b)))) hv).symm)


/-- One selected group leaf and a marker give at most two active fragments. -/
theorem local_active_bound (t : Tree (Option Nat)) (G : Finset Nat) (f : Nat → Fragment)
    (z : Fragment) (same : (labels t).Perm (none::G.toList.map some))
    (few : (G.filter (fun x => f x≠.empty)).card≤1) :
    (pieces (fun x => match x with | none => z | some y => f y) t).length≤2 := by
  classical
  let color := fun x : Option Nat => match x with | none => z | some y => f y
  let select := fun x : Nat => decide (f x≠.empty)
  have hcard : (G.toList.filter select).length = (G.filter (fun x => f x≠.empty)).card := by
    rw [← List.toFinset_card_of_nodup (G.nodup_toList.filter select)]
    congr 1
    ext x
    simp [select]
  have hsel : ∀ a : Nat, (if f a=.empty then (none : Option Fragment) else some (f a)).isSome = select a := by
    intro a
    by_cases ha : f a=.empty <;> simp [ha, select]
  have hp := (same.filterMap (fun x => if color x=.empty then none else some (color x))).length_eq
  rw [pieces_labels]
  change ((labels t).filterMap (fun x => if color x=.empty then none else some (color x))).length≤2
  rw [hp]
  by_cases hz : z=.empty
  · simpa [color, hz, List.length_filterMap_eq_countP, List.countP_map,
      List.countP_eq_length_filter, hsel, hcard] using (show (G.filter (fun x => f x≠.empty)).card≤2 by omega)
  · have hbound : (G.filter (fun x => f x≠.empty)).card+1≤2 := by omega
    simpa [color, hz, List.length_filterMap_eq_countP, List.countP_map,
      List.countP_eq_length_filter, hsel, hcard] using hbound

/-- If every edge has at most one selected group leaf, all local resolutions
are invisible to the query. This is the fixed-loss case of the decomposition. -/
theorem install_summary_fixed (B : Tree Nat) (G : Finset Nat → Finset Nat)
    (U V : Finset Nat → Tree (Option Nat)) (f : Nat → Fragment)
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm (none::(G e).toList.map some))
    (hV : ∀ e∈edgeNames B, (labels (V e)).Perm (none::(G e).toList.map some))
    (few : ∀ e∈edgeNames B, ((G e).filter (fun x => f x≠.empty)).card≤1) :
    summarize f (install U B) = summarize f (install V B) := by
  apply install_summary_congr
  intro e he z
  apply local_summary_invariant
  · exact (hU e he).trans (hV e he).symm
  · exact local_active_bound _ _ _ _ (hU e he) (few e he)

/-- A query with a unique group containing two of its leaves can depend only
on the local tree at that group. All other local choices are irrelevant. -/
theorem install_summary_owner (B : Tree Nat) (G : Finset Nat → Finset Nat)
    (U V : Finset Nat → Tree (Option Nat)) (f : Nat → Fragment) (owner : Finset Nat)
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm (none::(G e).toList.map some))
    (hV : ∀ e∈edgeNames B, (labels (V e)).Perm (none::(G e).toList.map some))
    (same : U owner = V owner)
    (few : ∀ e∈edgeNames B, e≠owner → ((G e).filter (fun x => f x≠.empty)).card≤1) :
    summarize f (install U B) = summarize f (install V B) := by
  apply install_summary_congr
  intro e he z
  by_cases ho : e=owner
  · subst e
    rw [same]
  · apply local_summary_invariant
    · exact (hU e he).trans (hV e he).symm
    · exact local_active_bound _ _ _ _ (hU e he) (few e he ho)

/-- The location function assigns every extra leaf to only one group. -/
theorem groups_disjoint (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e q : Finset Nat) (hne : e≠q) :
    Disjoint (extra.filter (fun x => loc x=e)) (extra.filter (fun x => loc x=q)) := by
  apply Finset.disjoint_left.mpr
  intro x he hq
  exact hne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hq).2)

/-- A three-leaf query cannot have two different groups with two active leaves. -/
theorem other_group_small (S G H : Finset Nat) (small : S.card≤3)
    (apart : Disjoint G H) (owner : 2≤(G∩S).card) : (H∩S).card≤1 := by
  have hd : Disjoint (G∩S) (H∩S) := apart.mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (G∩S)∪(H∩S) ⊆ S := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hc := (Finset.card_le_card hsub).trans small
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

/-- The fixed reference resolution at an edge retains its marker and all leaves. -/
noncomputable def localReference (G : Finset Nat → Finset Nat) (e : Finset Nat) : Tree (Option Nat) :=
  combLeaf none ((G e).toList.map some)

@[simp] theorem labels_localReference (G : Finset Nat → Finset Nat) (e : Finset Nat) :
    labels (localReference G e) = none::(G e).toList.map some := by
  simp [localReference]

def queryColor {α : Type*} [DecidableEq α] (r : Request α) (x : α) : Fragment :=
  if x=r.close₁ then .one 0 else if x=r.close₂ then .one 1 else
    if x=r.far then .one 2 else .empty

/-- The entire weighted objective is fixed if no query has two leaves in an
edge group. This proves the fixed summand case of the source decomposition. -/
theorem fixed_objective (B : Tree Nat) (G : Finset Nat → Finset Nat)
    (requests : List (Request Nat))
    (few : ∀ r∈requests, ∀ e∈edgeNames B,
      ((G e).filter (fun x => queryColor r x≠.empty)).card≤1)
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm (none::(G e).toList.map some)) :
    tripleLoss (install U B) requests = tripleLoss (install (localReference G) B) requests := by
  unfold tripleLoss
  congr 1
  apply List.map_congr_left
  intro r hr
  change (if summarize (queryColor r) (install U B)=.resolved 2 then 0 else r.weight) =
    (if summarize (queryColor r) (install (localReference G) B)=.resolved 2 then 0 else r.weight)
  rw [install_summary_fixed B G U (localReference G) (queryColor r) hU
    (fun e _ => by simp) (few r hr)]

/-- Substituting a tree for the unique marker contributes that tree's leaves
and exactly the group's remaining labels. -/
theorem clade_marked_substitution (t : Tree (Option Nat)) (G : Finset Nat)
    (below : Tree Nat) (same : (labels t).Perm (none::G.toList.map some)) :
    clade (substitute (fun o => match o with | none => below | some y => .tip y) t) =
      clade below ∪ G := by
  ext x
  simp only [mem_clade, labels_substitute, List.mem_flatMap, Finset.mem_union]
  constructor
  · rintro ⟨o, ho, hx⟩
    have hmem := same.mem_iff.mp ho
    rcases List.mem_cons.mp hmem with hnone | hsome
    · subst o
      exact Or.inl hx
    · obtain ⟨y, hy, ho⟩ := List.mem_map.mp hsome
      subst o
      have hxy : x=y := by simpa [labels] using hx
      subst x
      exact Or.inr (Finset.mem_toList.mp hy)
  · rintro (hx | hx)
    · exact ⟨none, same.mem_iff.mpr (by simp), hx⟩
    · exact ⟨some x, same.mem_iff.mpr (by simp [hx]), by simp [labels]⟩

/-- Installation has a leaf set determined only by the backbone and groups,
independently of the local resolutions. -/
theorem clade_install (B : Tree Nat) (G : Finset Nat → Finset Nat)
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm (none::(G e).toList.map some)) :
    clade (install U B) = clade B ∪ (edgeNames B).toFinset.biUnion G := by
  induction B with
  | tip x =>
    have hf : (fun o : Option Nat => Tree.tip (o.getD x)) =
        (fun o => match o with | none => Tree.tip x | some y => Tree.tip y) := by
      funext o
      cases o <;> rfl
    have hc := (congrArg (fun g => clade (substitute g (U {x})))) hf
    have hs := hc.trans (clade_marked_substitution (U {x}) (G {x}) (.tip x)
      (hU {x} (by simp [edgeNames])))
    simpa [install, edgeNames] using hs
  | fork a b ha hb =>
    have hca := ha (fun e he => hU e (List.mem_cons_of_mem _ (List.mem_append_left _ he)))
    have hcb := hb (fun e he => hU e (List.mem_cons_of_mem _ (List.mem_append_right _ he)))
    simp only [install]
    calc
      _ = clade (.fork (install U a) (install U b)) ∪ G (clade (.fork a b)) :=
        clade_marked_substitution (U (clade (.fork a b))) (G (clade (.fork a b)))
          (.fork (install U a) (install U b)) (hU _ (by simp [edgeNames]))
      _ = _ := by
        rw [clade_fork, hca, hcb]
        ext x
        simp [edgeNames, or_and_right, exists_or, or_comm, or_left_comm]

@[simp] theorem tripleLoss_append {α} [DecidableEq α] (t : Tree α)
    (a b : List (Request α)) : tripleLoss t (a++b) = tripleLoss t a+tripleLoss t b := by
  simp [tripleLoss]

/-- Independent per-query routes sum to the complete weighted decomposition. -/
theorem decomposition_of_query_routes (B : Tree Nat) (G : Finset Nat → Finset Nat)
    (requests : List (Request Nat))
    (routes : ∀ r∈requests, ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B, (labels (U e)).Perm (none::(G e).toList.map some)) →
      tripleLoss (install U B) [r] = C+
        ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B, (labels (U e)).Perm (none::(G e).toList.map some)) →
      tripleLoss (install U B) requests = C+
        ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  induction requests with
  | nil =>
    exact ⟨0, fun _ => [], by intros; simp [tripleLoss]⟩
  | cons r rs ih =>
    obtain ⟨Cr, Or, hr⟩ := routes r (by simp)
    obtain ⟨Cs, Os, hs⟩ := ih (fun q hq => routes q (by simp [hq]))
    refine ⟨Cr+Cs, fun e => Or e++Os e, ?_⟩
    intro U hU
    have hl : tripleLoss (install U B) (r::rs) =
        tripleLoss (install U B) [r]+tripleLoss (install U B) rs := by simp [tripleLoss]
    rw [hl, hr U hU, hs U hU]
    simp only [tripleLoss_append, List.sum_map_add]
    omega

@[simp] theorem combine_empty_right (x : Fragment) : combine x .empty=x := by
  cases x <;> rfl

@[simp] theorem combine_empty_left (x : Fragment) : combine .empty x=x := by
  cases x <;> rfl

theorem reduce_short_append (a b : List Fragment) (h : (a++b).length≤2) :
    reduce (a++b)=combine (reduce a) (reduce b) := by
  cases a with
  | nil => simp [reduce]
  | cons u a =>
    cases a with
    | nil => simp [reduce]
    | cons v a =>
      cases b with
      | nil => simp [reduce]
      | cons w b => simp at h

/-- The paper's short-fragment argument, exposed for the query routing proof. -/
theorem summarize_short (t : Tree α) (f : α → Fragment)
    (h : (pieces f t).length≤2) : summarize f t=reduce (pieces f t) := by
  induction t with
  | tip x => by_cases hx : f x=.empty <;> simp [summarize, pieces, hx, reduce]
  | fork a b ha hb =>
    simp only [pieces, List.length_append] at h
    rw [summarize, pieces, reduce_short_append _ _ (by simpa), ha (by omega), hb (by omega)]

theorem summarize_of_no_pieces (t : Tree α) (f : α → Fragment)
    (h : pieces f t=[]) : summarize f t=.empty := by
  rw [summarize_short t f (by simp [h]), h]
  rfl

theorem summarize_of_one_piece (t : Tree α) (f : α → Fragment) (x : Fragment)
    (h : pieces f t=[x]) : summarize f t=x := by
  rw [summarize_short t f (by simp [h]), h]
  simp [reduce]

/-- A marked local tree contributes its group's labels once and its lower
subtree once; this strengthens the clade identity to multiplicities. -/
theorem labels_marked_substitution (t : Tree (Option Nat)) (G : Finset Nat)
    (below : Tree Nat) (same : (labels t).Perm (none::G.toList.map some)) :
    (labels (substitute (fun o => match o with | none => below | some y => .tip y) t)).Perm
      (labels below++G.toList) := by
  have hp := same.flatMap_right (fun o => labels (match o with | none => below | some y => Tree.tip y))
  simpa [labels_substitute, labels, List.flatMap_map] using hp

theorem length_marked_substitution (t : Tree (Option Nat)) (G : Finset Nat)
    (below : Tree Nat) (same : (labels t).Perm (none::G.toList.map some)) :
    (labels (substitute (fun o => match o with | none => below | some y => .tip y) t)).length =
      (labels below).length+G.card := by
  simpa using (labels_marked_substitution t G below same).length_eq

/-- Installation adds each edge group once to the backbone leaf count. -/
theorem length_install (B : Tree Nat) (G : Finset Nat → Finset Nat)
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm (none::(G e).toList.map some)) :
    (labels (install U B)).length = (labels B).length+
      ((edgeNames B).map (fun e => (G e).card)).sum := by
  induction B with
  | tip x =>
    have hf : (fun o : Option Nat => Tree.tip (o.getD x)) =
        (fun o => match o with | none => Tree.tip x | some y => Tree.tip y) := by
      funext o
      cases o <;> rfl
    have hc := (congrArg (fun g => (labels (substitute g (U {x}))).length)) hf
    have hs := hc.trans (length_marked_substitution (U {x}) (G {x}) (.tip x)
      (hU {x} (by simp [edgeNames])))
    simpa [install, edgeNames, labels] using hs
  | fork a b ha hb =>
    have hca := ha (fun e he => hU e (List.mem_cons_of_mem _ (List.mem_append_left _ he)))
    have hcb := hb (fun e he => hU e (List.mem_cons_of_mem _ (List.mem_append_right _ he)))
    simp only [install]
    calc
      _ = (labels (.fork (install U a) (install U b))).length + (G (clade (.fork a b))).card :=
        length_marked_substitution (U (clade (.fork a b))) (G (clade (.fork a b)))
          (.fork (install U a) (install U b)) (hU _ (by simp [edgeNames]))
      _ = _ := by
        simp only [labels, List.length_append, hca, hcb, edgeNames, List.map_cons,
          List.map_append, List.sum_cons, List.sum_append]
        omega

theorem sum_list_toFinset {α} [DecidableEq α] (xs : List α) (unique : xs.Nodup) (f : α → Nat) :
    (xs.map f).sum = ∑ x∈xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp unique
    simp [ih hn.2, hn.1]

/-- Valid locations partition the extra labels across the actual edge list. -/
theorem group_card_sum (B : Tree Nat) (unique : (labels B).Nodup)
    (extra : Finset Nat) (loc : Nat → Finset Nat)
    (valid : ∀ x∈extra, loc x∈edgeNames B) :
    ((edgeNames B).map (fun e => (extra.filter (fun x => loc x=e)).card)).sum = extra.card := by
  let G := fun e => extra.filter (fun x => loc x=e)
  have hc : (edgeNames B).toFinset.biUnion G = extra := by
    ext x
    simp only [Finset.mem_biUnion, List.mem_toFinset, G, Finset.mem_filter]
    constructor
    · rintro ⟨e, he, hx, hl⟩
      exact hx
    · intro hx
      exact ⟨loc x, valid x hx, hx, rfl⟩
  have hd : ((edgeNames B).toFinset : Set (Finset Nat)).PairwiseDisjoint G := by
    intro e he q hq hne
    exact groups_disjoint extra loc e q hne
  rw [sum_list_toFinset _ (edgeNames_nodup B unique)]
  exact (Finset.card_biUnion hd).symm.trans (congrArg Finset.card hc)

theorem groups_union (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (valid : ∀ x∈extra, loc x∈edgeNames B) :
    (edgeNames B).toFinset.biUnion (fun e => extra.filter (fun x => loc x=e)) = extra := by
  ext x
  simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
  constructor
  · rintro ⟨e, he, hx, hl⟩
    exact hx
  · intro hx
    exact ⟨loc x, valid x hx, hx, rfl⟩

/-- Valid local trees assemble into a distinctly labeled tree on exactly the
backbone labels and extra leaves. -/
theorem install_nodup (B : Tree Nat) (unique : (labels B).Nodup)
    (extra : Finset Nat) (loc : Nat → Finset Nat) (apart : Disjoint extra (clade B))
    (valid : ∀ x∈extra, loc x∈edgeNames B)
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B,
      (labels (U e)).Perm (none::(extra.filter (fun x => loc x=e)).toList.map some)) :
    (labels (install U B)).Nodup := by
  have hc := clade_install B _ U hU
  rw [groups_union B extra loc valid] at hc
  have hl := length_install B _ U hU
  rw [group_card_sum B unique extra loc valid] at hl
  have hb : (clade B).card=(labels B).length := List.toFinset_card_of_nodup unique
  have hcard : ((labels (install U B)).toFinset).card=(labels (install U B)).length := by
    change (clade (install U B)).card = _
    rw [hc, Finset.card_union_of_disjoint apart.symm, hb, hl]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp hcard

end QuartetApprox
