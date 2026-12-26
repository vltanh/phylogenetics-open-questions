module
public import QuartetApprox.TreeWordRouteBodyFidelity
@[expose] public section
namespace QuartetApprox.TreeWordRouteData
open TreeWordRelabel (unary)
open TreeWordTripleData (requestLabels wantedRequest)

def classes (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) (m : Nat) :=
  (List.range m).map (TreeWordRouteStream.computedLeafClass B extra loc e)

@[simp] theorem classes_length (B : Tree Nat) (extra : Finset Nat)
    (loc : Nat → Finset Nat) (e : Finset Nat) (m : Nat) :
    (classes B extra loc e m).length=m := by simp [classes]

theorem class_get (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (m x : Nat) (hx : x< m) :
    (classes B extra loc e m)[x]'(by simpa only [classes_length] using hx)=
      TreeWordRouteStream.leafClass (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) x := by
  simp only [classes,List.getElem_map,List.getElem_range]
  exact TreeWordRouteStream.computedLeafClass_correct B extra loc e he x

/-- The literal class array used by the router has the exact source
projection semantics for every original proper triplet. -/
theorem emits_correct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (m : Nat) (values : Fin 3 → Nat)
    (bound : ∀ i,values i< m) (proper : [values 0,values 1,values 2].Nodup) (value : Fin 3) :
    TreeWordRouteBody.emits (classes B extra loc e m) values
      (fun i => by simpa only [classes_length] using bound i) value=
      TreeWordRouteProgram.requestBits
        ((localRoute (placementGroup extra loc e)
          (edgeBelow (sortedReference (placementGroup extra loc)) B e) (wantedRequest values value)).map
            (mapRequest optionCode)) := by
  have hv : values=![values 0,values 1,values 2] := by funext i; fin_cases i <;> rfl
  have hp := profileRequest_proper [values 0,values 1,values 2] rfl proper value
  rw [← TreeWordTripleData.wantedRequest_eq] at hp
  have properWanted : [(wantedRequest values value).close₁,(wantedRequest values value).close₂,
      (wantedRequest values value).far].Nodup := by simpa only [← hv] using hp
  unfold TreeWordRouteBody.emits
  rw [class_get B extra loc e he m _ (bound _),class_get B extra loc e he m _ (bound _),
    class_get B extra loc e he m _ (bound _)]
  exact congrArg TreeWordRouteProgram.requestBits (TreeWordRouteStream.finiteRoute_correct
    (placementGroup extra loc e) _ (wantedRequest values value) properWanted)

theorem routed_bytes (source : List (Request Nat)) (route : Request Nat → Option (Request (Option Nat))) :
    source.flatMap (fun r => TreeWordRouteProgram.requestBits ((route r).map (mapRequest optionCode)))=
      encodeWords (((source.filterMap route).map (mapRequest optionCode)).map TreeWordLocalInput.requestWord) := by
  induction source with
  | nil => rfl
  | cons r rs ih =>
    cases hr : route r <;>
      simp [List.filterMap_cons,hr,TreeWordRouteProgram.requestBits,encodeWords,List.flatMap_map] at ih ⊢ <;>
      exact ih

theorem source_bytes (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (source : List (Request Nat))
    (proper : ∀ r∈source,[r.close₁,r.close₂,r.far].Nodup) :
    source.flatMap (fun r => TreeWordRouteProgram.requestBits
      ((localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) r).map (mapRequest optionCode)))=
      encodeWords ((TreeWordLocalInput.requests B extra loc source e).map TreeWordLocalInput.requestWord) := by
  rw [TreeWordRouteStream.encoded_direct B extra loc e he source proper]
  exact routed_bytes source _

/-- Strict-triple order, the original profile tags and the exact agreed
local solver bytes coincide; no abstract request matrix is supplied. -/
theorem query_bytes (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (m : Nat) (data : Profile) :
    (choose 3 (List.range m)).flatMap (fun tri => TreeWordRouteProgram.requestBits
      ((localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) (profileRequest tri (data tri))).map
          (mapRequest optionCode)))=
      encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests m data) e).map
        TreeWordLocalInput.requestWord) := by
  simpa only [completeRequests,List.flatMap_map] using source_bytes B extra loc e he
    (completeRequests m data) (fun r hr => (completeRequests_proper m data r hr).1)

end QuartetApprox.TreeWordRouteData
