module
public import QuartetApprox.TreeWordLocalInput
@[expose] public section
namespace QuartetApprox.TreeWordRouteStream

theorem localRoute_large (G : Finset Nat) (below : Tree Nat) (r : Request Nat)
    (proper : [r.close₁,r.close₂,r.far].Nodup) (routed : localRoute G below r≠none) :
    2 ≤ (G.filter (fun x => queryColor r x≠.empty)).card := by
  have h12 : r.close₁≠r.close₂ := by intro h; simp [h] at proper
  have h13 : r.close₁≠r.far := by intro h; simp [h] at proper
  have h23 : r.close₂≠r.far := by intro h; simp [h] at proper
  have hpair : (r.close₁∈G ∧ r.close₂∈G) ∨ (r.close₁∈G ∧ r.far∈G) ∨
      (r.close₂∈G ∧ r.far∈G) := by
    by_cases ha : r.close₁∈G <;> by_cases hb : r.close₂∈G <;>
      by_cases hc : r.far∈G <;> simp_all [localRoute]
  have mem1 (h : r.close₁∈G) : r.close₁∈G.filter (fun x => queryColor r x≠.empty) :=
    Finset.mem_filter.mpr ⟨h,by simp [queryColor]⟩
  have mem2 (h : r.close₂∈G) : r.close₂∈G.filter (fun x => queryColor r x≠.empty) :=
    Finset.mem_filter.mpr ⟨h,by rw [queryColor_nonempty_iff]; simp⟩
  have mem3 (h : r.far∈G) : r.far∈G.filter (fun x => queryColor r x≠.empty) :=
    Finset.mem_filter.mpr ⟨h,by rw [queryColor_nonempty_iff]; simp⟩
  rcases hpair with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
  · exact Finset.one_lt_card.mpr ⟨_,mem1 ha,_,mem2 hb,h12⟩
  · exact Finset.one_lt_card.mpr ⟨_,mem1 ha,_,mem3 hc,h13⟩
  · exact Finset.one_lt_card.mpr ⟨_,mem2 hb,_,mem3 hc,h23⟩

theorem owner_of_large (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (r : Request Nat)
    (large : 2 ≤ ((placementGroup extra loc e).filter (fun x => queryColor r x≠.empty)).card) :
    requestOwner B extra loc r=some e := by
  let G := placementGroup extra loc
  let S : Finset Nat := {r.close₁,r.close₂,r.far}
  have hS : S.card ≤ 3 := by
    have h1 := Finset.card_insert_le r.close₁ ({r.close₂,r.far} : Finset Nat)
    have h2 := Finset.card_insert_le r.close₂ ({r.far} : Finset Nat)
    simp only [Finset.card_singleton] at h2
    dsimp [S]
    omega
  have hfilter (q : Finset Nat) : (G q).filter (fun x => queryColor r x≠.empty)=G q∩S := by
    ext x
    simp [queryColor_nonempty_iff,S]
  cases ho : requestOwner B extra loc r with
  | none =>
    have hn := List.find?_eq_none.mp ho e he
    have hn' : ¬2 ≤ ((placementGroup extra loc e).filter (fun x => queryColor r x≠.empty)).card := by
      simpa only [decide_eq_true_eq] using hn
    exact False.elim (hn' large)
  | some owner =>
    have howner : 2 ≤ ((G owner).filter (fun x => queryColor r x≠.empty)).card :=
      of_decide_eq_true (List.find?_some
        (p := fun q => decide (2 ≤ ((G q).filter (fun x => queryColor r x≠.empty)).card)) ho)
    by_cases eq : owner=e
    · simp only [eq]
    · have hd : Disjoint (G e) (G owner) := groups_disjoint extra loc e owner (Ne.symm eq)
      have largeG : 2 ≤ ((G e).filter (fun x => queryColor r x≠.empty)).card := large
      rw [hfilter] at largeG
      have small := other_group_small S (G e) (G owner) hS hd largeG
      rw [← hfilter] at small
      omega

/-- For a proper source triple, a per-edge filter is exactly the original
unique-owner projection. No global owner search is needed in its program. -/
theorem one_direct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (r : Request Nat)
    (proper : [r.close₁,r.close₂,r.far].Nodup) :
    projectedOneRequests B extra loc e r=
      (localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) r).toList := by
  cases hl : localRoute (placementGroup extra loc e)
      (edgeBelow (sortedReference (placementGroup extra loc)) B e) r with
  | some q =>
    have large := localRoute_large _ _ r proper (by rw [hl]; simp)
    have ho := owner_of_large B extra loc e he r large
    simp only [projectedOneRequests,projectedRoute,ho,hl,ite_true,Option.toList_some]
  | none =>
    cases ho : requestOwner B extra loc r with
    | none => simp only [projectedOneRequests,projectedRoute,ho,hl,Option.toList_none]
    | some owner =>
      by_cases eq : e=owner
      · subst owner
        simp only [projectedOneRequests,projectedRoute,ho,hl,Option.toList_none]
      · cases hlocal : localRoute (placementGroup extra loc owner)
          (edgeBelow (sortedReference (placementGroup extra loc)) B owner) r <;>
          simp only [projectedOneRequests,projectedRoute,ho,hlocal,hl,eq,ite_false,Option.toList_none]

theorem requests_direct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (source : List (Request Nat))
    (proper : ∀ r∈source,[r.close₁,r.close₂,r.far].Nodup) :
    projectedRequests B extra loc source e=source.filterMap
      (localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e)) := by
  induction source with
  | nil => rfl
  | cons r rs ih =>
    have hp := proper r (by simp)
    have ht := ih (fun q hq => proper q (List.mem_cons_of_mem r hq))
    change projectedOneRequests B extra loc e r ++ projectedRequests B extra loc rs e=_
    rw [one_direct B extra loc e he r hp,ht]
    cases hroute : localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) r <;> simp [hroute]

theorem complete_direct (m : Nat) (data : Profile) (B : Tree Nat)
    (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) (he : e∈edgeNames B) :
    projectedRequests B extra loc (completeRequests m data) e=(completeRequests m data).filterMap
      (localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e)) :=
  requests_direct B extra loc e he _ (fun r hr => (completeRequests_proper m data r hr).1)

end QuartetApprox.TreeWordRouteStream
