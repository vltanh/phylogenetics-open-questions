module
public import QuartetApprox.IndividualRequest
@[expose] public section
namespace QuartetApprox

/-- A local objective assigned to one actual edge is counted exactly once. -/
theorem one_edge_objective (edges : List (Finset Nat)) (unique : edges.Nodup)
    (owner : Finset Nat) (member : owner∈edges)
    (U : Finset Nat → Tree (Option Nat)) (queries : List (Request (Option Nat))) :
    (edges.map (fun e => tripleLoss (U e) (if e=owner then queries else []))).sum =
      tripleLoss (U owner) queries := by
  classical
  rw [sum_list_toFinset edges unique]
  rw [Finset.sum_eq_single owner]
  · simp
  · intro e he hne
    simp [hne, tripleLoss]
  · intro h
    exact False.elim (h (List.mem_toFinset.mpr member))

/-- Each query is fixed or is routed to the unique group owning two of its
leaves, with the lower-subtree marker retained. -/
theorem single_query_decomposition (B : Tree Nat) (extra : Finset Nat)
    (loc : Nat → Finset Nat) (unique : (labels B).Nodup)
    (apart : Disjoint extra (clade B)) (valid : ∀ x∈extra, loc x∈edgeNames B)
    (r : Request Nat) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B, (labels (U e)).Perm
        (none::(extra.filter (fun x => loc x=e)).toList.map some)) →
      tripleLoss (install U B) [r]=C+
        ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  classical
  let G := fun e => extra.filter (fun x => loc x=e)
  let ref := localReference G
  have href : ∀ e∈edgeNames B, (labels (ref e)).Perm (none::(G e).toList.map some) := by
    intro e he
    simp [ref]
  by_cases owns : ∃ e∈edgeNames B, 2≤((G e).filter (fun x => queryColor r x≠.empty)).card
  · obtain ⟨owner, howner, large⟩ := owns
    let S : Finset Nat := {r.close₁,r.close₂,r.far}
    have hS : S.card≤3 := by
      have h1 := Finset.card_insert_le r.close₁ ({r.close₂,r.far} : Finset Nat)
      have h2 := Finset.card_insert_le r.close₂ ({r.far} : Finset Nat)
      simp only [Finset.card_singleton] at h2
      dsimp [S]
      omega
    have hfilter (e : Finset Nat) : (G e).filter (fun x => queryColor r x≠.empty)=G e∩S := by
      ext x
      simp [queryColor_nonempty_iff, S]
    have other : ∀ e∈edgeNames B, e≠owner → ((G e).filter (fun x => queryColor r x≠.empty)).card≤1 := by
      intro e he hne
      have hd : Disjoint (G owner) (G e) := groups_disjoint extra loc owner e (Ne.symm hne)
      have hl : 2≤(G owner∩S).card := by simpa [hfilter] using large
      simpa [hfilter] using other_group_small S (G owner) (G e) hS hd hl
    have hmarkers : ∀ e∈edgeNames B, (labels (ref e)).count none=1 := by
      intro e he
      have hz : ((G e).toList.map some).count (none : Option Nat)=0 :=
        List.count_eq_zero.mpr (by simp)
      simp [ref, labels_localReference, hz]
    obtain ⟨C, below, hole, context⟩ := install_local_context B ref unique hmarkers owner howner
    have hplug (W : Tree (Option Nat)) : install (Function.update ref owner W) B=plug C (plug W below) := by
      refine (context W).trans ?_
      apply congrArg (plug C)
      unfold plug
      apply congrArg (fun g => substitute g W)
      funext o
      cases o <;> rfl
    have hbase := hplug (ref owner)
    rw [Function.update_eq_self owner ref] at hbase
    have hn : (labels (plug C (plug (ref owner) below))).Nodup := by
      rw [← hbase]
      exact install_nodup B unique extra loc apart valid ref href
    obtain ⟨fixed, queries, route⟩ := marked_context_route C (ref owner) (G owner) below
      hole (href owner howner) hn r
    refine ⟨fixed, fun e => if e=owner then queries else [], ?_⟩
    intro U hU
    let V := Function.update ref owner (U owner)
    have hV : ∀ e∈edgeNames B, (labels (V e)).Perm (none::(G e).toList.map some) := by
      intro e he
      by_cases h : e=owner
      · subst e
        simpa [V] using hU owner howner
      · simpa [V, Function.update_of_ne h] using href e he
    have hs := install_summary_owner B G U V (queryColor r) owner hU hV (by simp [V]) other
    have hl : tripleLoss (install U B) [r]=tripleLoss (install V B) [r] := by
      simp only [tripleLoss_one, hs]
    calc
      _ = tripleLoss (install V B) [r] := hl
      _ = fixed+tripleLoss (U owner) queries := by
        rw [show install V B=plug C (plug (U owner) below) from hplug (U owner)]
        exact route (U owner) (hU owner howner)
      _ = _ := by
        rw [one_edge_objective (edgeNames B) (edgeNames_nodup B unique) owner howner U queries]
  · have few : ∀ e∈edgeNames B, ((G e).filter (fun x => queryColor r x≠.empty)).card≤1 := by
      intro e he
      have hn : ¬2≤((G e).filter (fun x => queryColor r x≠.empty)).card :=
        fun h => owns ⟨e,he,h⟩
      omega
    refine ⟨tripleLoss (install ref B) [r], fun _ => [], ?_⟩
    intro U hU
    have hf := fixed_objective B G [r] (by
      intro q hq
      have hqr : q=r := List.mem_singleton.mp hq
      subst q
      exact few) U hU
    simpa [tripleLoss] using hf

/-- The complete source weighted decomposition, on genuine installed trees. -/
theorem actual_weighted_decomposition (B : Tree Nat) (extra : Finset Nat)
    (loc : Nat → Finset Nat) (unique : (labels B).Nodup)
    (apart : Disjoint extra (clade B)) (valid : ∀ x∈extra, loc x∈edgeNames B)
    (requests : List (Request Nat)) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B, (labels (U e)).Perm
        (none::(extra.filter (fun x => loc x=e)).toList.map some)) →
      tripleLoss (install U B) requests=C+
        ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  exact decomposition_of_query_routes B (fun e => extra.filter (fun x => loc x=e)) requests
    (fun r _ => single_query_decomposition B extra loc unique apart valid r)

end QuartetApprox
