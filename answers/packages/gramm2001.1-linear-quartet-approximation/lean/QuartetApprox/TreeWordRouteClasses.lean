module
public import QuartetApprox.TreeWordRouteBelow
@[expose] public section
namespace QuartetApprox.TreeWordRouteStream

/-- Three fixed control classes:0 is the current edge group,1 is its
lower subtree outside that group, and2 is outside both. -/
def leafClass (G : Finset Nat) (below : Tree Nat) (x : Nat) : Fin 3 :=
  if x∈G then 0 else if x∈labels below then 1 else 2

def routes (a b c : Fin 3) : Bool := decide
  ((a=0 ∧ b=0 ∧ c≠2) ∨ (a=0 ∧ c=0 ∧ b≠2) ∨ (b=0 ∧ c=0 ∧ a≠2))

def finiteRoute (a b c : Fin 3) (r : Request Nat) : Option (Request Nat) :=
  if routes a b c then some ⟨if a=0 then r.close₁+1 else 0,
    if b=0 then r.close₂+1 else 0,if c=0 then r.far+1 else 0,r.weight⟩ else none

/-- The finite routing table implements the original local projection,
including the exact marker placement in every missing-label case. -/
theorem finiteRoute_correct (G : Finset Nat) (below : Tree Nat) (r : Request Nat)
    (proper : [r.close₁,r.close₂,r.far].Nodup) :
    finiteRoute (leafClass G below r.close₁) (leafClass G below r.close₂)
      (leafClass G below r.far) r=(localRoute G below r).map (mapRequest optionCode) := by
  have h12 : r.close₁≠r.close₂ := by intro h; simp [h] at proper
  have h13 : r.close₁≠r.far := by intro h; simp [h] at proper
  have h23 : r.close₂≠r.far := by intro h; simp [h] at proper
  by_cases ha : r.close₁∈G <;> by_cases hb : r.close₂∈G <;> by_cases hc : r.far∈G <;>
    by_cases la : r.close₁∈labels below <;> by_cases lb : r.close₂∈labels below <;>
    by_cases lc : r.far∈labels below <;>
    simp_all [finiteRoute,routes,leafClass,localRoute,mapRequest,optionCode,missingMap,
      Ne.symm h12,Ne.symm h13,Ne.symm h23]

def computedLeafClass (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (x : Nat) : Fin 3 :=
  if x∈extra ∧ loc x=e then 0
  else if x∈e ∨ (x∈extra ∧ loc x∈lowerEdges B e) then 1 else 2

/-- A class array may be built from actual backbone leaves and placement
IDs using only the backbone's fixed descendant table. -/
theorem computedLeafClass_correct (B : Tree Nat) (extra : Finset Nat)
    (loc : Nat → Finset Nat) (e : Finset Nat) (he : e∈edgeNames B) (x : Nat) :
    computedLeafClass B extra loc e x=leafClass (placementGroup extra loc e)
      (edgeBelow (sortedReference (placementGroup extra loc)) B e) x := by
  simp only [computedLeafClass,leafClass,placementGroup,Finset.mem_filter,
    below_membership B extra loc e he x]

end QuartetApprox.TreeWordRouteStream
