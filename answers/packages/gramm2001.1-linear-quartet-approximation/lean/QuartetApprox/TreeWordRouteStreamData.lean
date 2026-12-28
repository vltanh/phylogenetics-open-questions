module
public import QuartetApprox.TreeWordRouteGuard
public import QuartetApprox.TreeWordTripleStreamData
@[expose] public section
namespace QuartetApprox.TreeWordRouteStreamData
open TreeWordTripleData (StrictTriple requestLabels wantedRequest tripleQueries choose_range_triple)

/-- Total semantic output, with an unused out-of-range default. Actual
program calls prove all three indices lie in the complete class array. -/
def emit (classes : List (Fin 3)) (values : Fin 3 → Nat) (value : Fin 3) :=
  TreeWordRouteProgram.requestBits (TreeWordRouteStream.finiteRoute
    (classes.getD (values (requestLabels value 0)) 2)
    (classes.getD (values (requestLabels value 1)) 2)
    (classes.getD (values (requestLabels value 2)) 2) (wantedRequest values value))

theorem emits_total (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) :
    TreeWordRouteBody.emits classes values cover value=emit classes values value := by
  simp only [TreeWordRouteBody.emits,emit,List.getD_eq_getElem classes 2 (cover _)]

def thirdWords (n x y : Nat) (classes : List (Fin 3)) (data : Profile) :=
  (List.range n).flatMap (fun z => if StrictTriple x y z then emit classes ![x,y,z] (data [x,y,z]) else [])
def secondWords (n x : Nat) (classes : List (Fin 3)) (data : Profile) :=
  (List.range n).flatMap (fun y => thirdWords n x y classes data)
def allWords (n : Nat) (classes : List (Fin 3)) (data : Profile) :=
  (List.range n).flatMap (fun x => secondWords n x classes data)
def queryWord (classes : List (Fin 3)) (tri : List Nat) (value : Fin 3) :=
  match tri with
  | [x,y,z] => emit classes ![x,y,z] value
  | _ => []

theorem allWords_order (n : Nat) (classes : List (Fin 3)) (data : Profile) :
    allWords n classes data=(choose 3 (List.range n)).flatMap (fun tri => queryWord classes tri (data tri)) := by
  rw [choose_range_triple]
  simp only [allWords,secondWords,thirdWords,tripleQueries,List.flatMap_assoc]
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y hy
  apply List.flatMap_congr
  intro z hz
  by_cases hs : StrictTriple x y z <;> simp [hs,queryWord]

theorem queryWord_correct (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n : Nat) (tri : List Nat)
    (htri : tri∈choose 3 (List.range n)) (value : Fin 3) :
    queryWord (TreeWordRouteData.classes B extra loc e n) tri value=
      TreeWordRouteProgram.requestBits ((localRoute (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) (profileRequest tri value)).map
          (mapRequest optionCode)) := by
  have ht := (mem_choose 3 _ _).mp htri
  have proper := List.nodup_range.sublist ht.1
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp ht.2
  have bound (i : Fin 3) : (![x,y,z] i)<n := by
    have hm : (![x,y,z] i)∈[x,y,z] := by fin_cases i <;> simp
    exact List.mem_range.mp (ht.1.subset hm)
  have hd := TreeWordRouteData.emits_correct B extra loc e he n ![x,y,z] bound proper value
  simpa only [emits_total,queryWord,TreeWordTripleData.wantedRequest_eq] using hd

/-- The actual three-loop emissions are precisely the agreed local solver
request stream, in the original strict-triple order. -/
theorem allWords_bytes (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n : Nat) (data : Profile) :
    allWords n (TreeWordRouteData.classes B extra loc e n) data=
      encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
        TreeWordLocalInput.requestWord) := by
  rw [allWords_order,← TreeWordRouteData.query_bytes B extra loc e he n data]
  apply List.flatMap_congr
  intro tri htri
  exact queryWord_correct B extra loc e he n tri htri (data tri)

end QuartetApprox.TreeWordRouteStreamData
