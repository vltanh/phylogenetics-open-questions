module
public import QuartetApprox.TreeWordRouteStream
@[expose] public section
namespace QuartetApprox.TreeWordRouteStream

theorem missingMap_injective (z : Nat) : Function.Injective (missingMap z) := by
  intro x y h
  by_cases hx : x=z <;> by_cases hy : y=z <;> simp_all [missingMap]

/-- Proper source requests are already proper and covered after local
routing. The original sanitizer therefore retains exactly the routed list. -/
theorem localRoute_good (G : Finset Nat) (below : Tree Nat) (r : Request Nat)
    (proper : [r.close₁,r.close₂,r.far].Nodup) (q : Request (Option Nat))
    (routed : localRoute G below r=some q) :
    goodRequest (insert none (G.image some)) q=true := by
  let domain : Finset (Option Nat) := insert none (G.image some)
  have goodSome (h1 : r.close₁∈G) (h2 : r.close₂∈G) (h3 : r.far∈G) :
      goodRequest domain (mapRequest some r)=true := by
    apply (goodRequest_iff _ _).mpr
    refine ⟨request_proper_relabel some (Option.some_injective Nat) r proper,?_⟩
    intro x hx
    simp only [mapRequest,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [domain,h1,h2,h3]
  have goodMissing (z : Nat)
      (cover : ∀ x∈[r.close₁,r.close₂,r.far],x=z ∨ x∈G) :
      goodRequest domain (mapRequest (missingMap z) r)=true := by
    apply (goodRequest_iff _ _).mpr
    refine ⟨request_proper_relabel (missingMap z) (missingMap_injective z) r proper,?_⟩
    intro x hx
    have hxmap : x∈[r.close₁,r.close₂,r.far].map (missingMap z) := hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxmap
    rcases cover y hy with h | h
    · simp [domain,missingMap,h]
    · by_cases hz : y=z <;> simp [domain,missingMap,hz,h]
  unfold localRoute at routed
  split_ifs at routed <;> cases routed
  all_goals first
    | exact goodSome (by assumption) (by assumption) (by assumption)
    | apply goodMissing
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp_all

theorem sanitized_direct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (source : List (Request Nat))
    (proper : ∀ r∈source,[r.close₁,r.close₂,r.far].Nodup) :
    sanitizedRequests (localDomain extra loc e) (projectedRequests B extra loc source e)=
      source.filterMap (localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e)) := by
  rw [requests_direct B extra loc e he source proper]
  unfold sanitizedRequests
  apply List.filter_eq_self.mpr
  intro q hq
  obtain ⟨r,hr,hroute⟩ := List.mem_filterMap.mp hq
  exact localRoute_good (placementGroup extra loc e) _ r (proper r hr) q hroute

theorem encoded_direct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (source : List (Request Nat))
    (proper : ∀ r∈source,[r.close₁,r.close₂,r.far].Nodup) :
    TreeWordLocalInput.requests B extra loc source e=
      (source.filterMap (localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e))).map (mapRequest optionCode) := by
  exact congrArg (List.map (mapRequest optionCode)) (sanitized_direct B extra loc e he source proper)

end QuartetApprox.TreeWordRouteStream
