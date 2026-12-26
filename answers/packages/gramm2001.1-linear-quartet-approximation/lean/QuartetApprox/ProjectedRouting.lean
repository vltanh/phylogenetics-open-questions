module
public import QuartetApprox.ExplicitLocalRouting
public import QuartetApprox.Decomposition
@[expose] public section
namespace QuartetApprox

def placementGroup (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) : Finset Nat :=
  extra.filter (fun x => loc x=e)

def requestOwner (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat) (r : Request Nat) : Option (Finset Nat) :=
  (edgeNames B).find? (fun e => decide (2≤((placementGroup extra loc e).filter (fun x => queryColor r x≠.empty)).card))

def projectedRoute (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat) (r : Request Nat) :
    Option (Finset Nat × Request (Option Nat)) :=
  match requestOwner B extra loc r with
  | none => none
  | some e =>
    match localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) r with
    | none => none
    | some q => some (e,q)

def projectedOneFixed (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat) (r : Request Nat) : Nat :=
  match projectedRoute B extra loc r with
  | none => tripleLoss (install (sortedReference (placementGroup extra loc)) B) [r]
  | some _ => 0

def projectedOneRequests (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (r : Request Nat) : List (Request (Option Nat)) :=
  match projectedRoute B extra loc r with
  | none => []
  | some (owner,q) => if e=owner then [q] else []

def projectedFixed (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat) (requests : List (Request Nat)) : Nat :=
  (requests.map (projectedOneFixed B extra loc)).sum

def projectedRequests (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (requests : List (Request Nat)) (e : Finset Nat) : List (Request (Option Nat)) :=
  requests.flatMap (projectedOneRequests B extra loc e)

/-- Correctness of the explicit executable projection of one actual weighted
request, including the selected owning edge and all fixed-loss cases. -/
theorem projected_one_correct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (unique : (labels B).Nodup) (apart : Disjoint extra (clade B))
    (valid : ∀ x∈extra, loc x∈edgeNames B) (r : Request Nat)
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm (none::(placementGroup extra loc e).toList.map some)) :
    tripleLoss (install U B) [r]=projectedOneFixed B extra loc r+
      ((edgeNames B).map (fun e => tripleLoss (U e) (projectedOneRequests B extra loc e r))).sum := by
  let G := placementGroup extra loc
  let ref := sortedReference G
  have href : ∀ e∈edgeNames B, (labels (ref e)).Perm (none::(G e).toList.map some) :=
    fun e _ => sortedReference_labels G e
  cases howner : requestOwner B extra loc r with
  | none =>
    have hfind : (edgeNames B).find? (fun e => decide (2≤((G e).filter (fun x => queryColor r x≠.empty)).card))=none := howner
    have few : ∀ e∈edgeNames B, ((G e).filter (fun x => queryColor r x≠.empty)).card≤1 := by
      intro e he
      have hn : ¬2≤((G e).filter (fun x => queryColor r x≠.empty)).card := by
        simpa only [decide_eq_true_eq] using List.find?_eq_none.mp hfind e he
      omega
    have hs := install_summary_fixed B G U ref (queryColor r) hU href few
    have hloss : tripleLoss (install U B) [r]=tripleLoss (install ref B) [r] := by simp only [tripleLoss_one,hs]
    have hroute : projectedRoute B extra loc r=none := by simp only [projectedRoute,howner]
    simpa [projectedOneFixed,projectedOneRequests,hroute,tripleLoss,ref,G] using hloss
  | some owner =>
    have hfind : (edgeNames B).find? (fun e => decide (2≤((G e).filter (fun x => queryColor r x≠.empty)).card))=some owner := howner
    have hmem : owner∈edgeNames B := List.mem_of_find?_eq_some hfind
    have large : 2≤((G owner).filter (fun x => queryColor r x≠.empty)).card := by
      exact of_decide_eq_true (List.find?_some
        (p := fun e => decide (2≤((G e).filter (fun x => queryColor r x≠.empty)).card)) hfind)
    let S : Finset Nat := {r.close₁,r.close₂,r.far}
    have hS : S.card≤3 := by
      have h1 := Finset.card_insert_le r.close₁ ({r.close₂,r.far} : Finset Nat)
      have h2 := Finset.card_insert_le r.close₂ ({r.far} : Finset Nat)
      simp only [Finset.card_singleton] at h2
      dsimp [S]
      omega
    have hfilter (e : Finset Nat) : (G e).filter (fun x => queryColor r x≠.empty)=G e∩S := by
      ext x
      simp [queryColor_nonempty_iff,S]
    have other : ∀ e∈edgeNames B, e≠owner → ((G e).filter (fun x => queryColor r x≠.empty)).card≤1 := by
      intro e he hne
      have hd : Disjoint (G owner) (G e) := groups_disjoint extra loc owner e (Ne.symm hne)
      have hl : 2≤(G owner∩S).card := by simpa [hfilter] using large
      simpa [hfilter] using other_group_small S (G owner) (G e) hS hd hl
    have markers : ∀ e∈edgeNames B, (labels (ref e)).count none=1 := fun e _ => sortedReference_holes G e
    have hcontext := edge_context_spec B ref unique markers owner hmem
    let C := edgeContext ref B owner
    let below := edgeBelow ref B owner
    have hplug (W : Tree (Option Nat)) : install (Function.update ref owner W) B=plug C (plug W below) := hcontext.2 W
    have hbase : install ref B=plug C (plug (ref owner) below) := by
      simpa only [Function.update_eq_self] using hplug (ref owner)
    have hnd : (labels (plug C (plug (ref owner) below))).Nodup := by
      rw [← hbase]
      exact install_nodup B unique extra loc apart valid ref href
    let V := Function.update ref owner (U owner)
    have hV : ∀ e∈edgeNames B, (labels (V e)).Perm (none::(G e).toList.map some) := by
      intro e he
      by_cases h : e=owner
      · subst e
        simpa [V] using hU owner hmem
      · simpa [V,Function.update_of_ne h] using href e he
    have hsummary := install_summary_owner B G U V (queryColor r) owner hU hV (by simp [V]) other
    have hglobal : tripleLoss (install U B) [r]=tripleLoss (plug C (plug (U owner) below)) [r] := by
      have hstep : tripleLoss (install U B) [r]=tripleLoss (install V B) [r] := by simp only [tripleLoss_one,hsummary]
      exact hstep.trans (congrArg (fun t => tripleLoss t [r]) (hplug (U owner)))
    have hlocal := localRoute_correct C (ref owner) (G owner) below hcontext.1 (href owner hmem) hnd r (U owner) (hU owner hmem)
    rw [← hglobal,← hbase] at hlocal
    cases hquery : localRoute (G owner) below r with
    | none =>
      have hroute : projectedRoute B extra loc r=none := by
        simp only [projectedRoute,howner]
        change (match localRoute (G owner) below r with | none => none | some q => some (owner,q))=none
        rw [hquery]
      rw [hquery] at hlocal
      simpa [projectedOneFixed,projectedOneRequests,hroute,tripleLoss,ref,G] using hlocal
    | some q =>
      have hroute : projectedRoute B extra loc r=some (owner,q) := by
        simp only [projectedRoute,howner]
        change (match localRoute (G owner) below r with | none => none | some q => some (owner,q))=some (owner,q)
        rw [hquery]
      have hsum := one_edge_objective (edgeNames B) (edgeNames_nodup B unique) owner hmem U [q]
      rw [hquery] at hlocal
      simpa only [projectedOneFixed,projectedOneRequests,hroute,zero_add,hsum] using hlocal

/-- The executable projection satisfies the full weighted decomposition for
every valid family of actual local trees. -/
theorem projected_correct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (unique : (labels B).Nodup) (apart : Disjoint extra (clade B))
    (valid : ∀ x∈extra, loc x∈edgeNames B) (requests : List (Request Nat))
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm
      (none::(placementGroup extra loc e).toList.map some)) :
    tripleLoss (install U B) requests=projectedFixed B extra loc requests+
      ((edgeNames B).map (fun e => tripleLoss (U e)
        (projectedRequests B extra loc requests e))).sum := by
  induction requests with
  | nil => simp [projectedFixed,projectedRequests,tripleLoss]
  | cons r rs ih =>
    have hhead := projected_one_correct B extra loc unique apart valid r U hU
    have hloss : tripleLoss (install U B) (r::rs)=
        tripleLoss (install U B) [r]+tripleLoss (install U B) rs := by
      simp [tripleLoss]
    rw [hloss,hhead,ih]
    simp only [projectedFixed,List.map_cons,List.sum_cons,projectedRequests,
      List.flatMap_cons,tripleLoss_append,List.sum_map_add]
    omega

/-- A computed source-format local problem: its first component is the fixed
cost and its second is the weighted request list for each actual edge. -/
def projectedProblem (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (requests : List (Request Nat)) : Nat × (Finset Nat → List (Request (Option Nat))) :=
  (projectedFixed B extra loc requests,projectedRequests B extra loc requests)

/-- The original existential decomposition has this explicit executable
witness; no objective or representative is selected by classical choice. -/
theorem projectedProblem_spec (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (unique : (labels B).Nodup) (apart : Disjoint extra (clade B))
    (valid : ∀ x∈extra, loc x∈edgeNames B) (requests : List (Request Nat))
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm
      (none::(extra.filter (fun x => loc x=e)).toList.map some)) :
    tripleLoss (install U B) requests=(projectedProblem B extra loc requests).1+
      ((edgeNames B).map (fun e => tripleLoss (U e)
        ((projectedProblem B extra loc requests).2 e))).sum := by
  exact projected_correct B extra loc unique apart valid requests U hU

end QuartetApprox
