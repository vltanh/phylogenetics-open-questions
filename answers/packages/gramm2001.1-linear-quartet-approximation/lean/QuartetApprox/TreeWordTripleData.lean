module
public import QuartetApprox.TreeWordScoreData
public import QuartetApprox.ProfileRequests
@[expose] public section
namespace QuartetApprox.TreeWordTripleData
open TreeWordRelabel (unary)
open AnchorInputMachine (choose_range_first choose_range_above)

def StrictTriple (x y z : Nat) : Prop := x< y ∧ y< z
instance (x y z : Nat) : Decidable (StrictTriple x y z) := inferInstanceAs (Decidable (x< y ∧ y< z))

def tripleQueries (n : Nat) : List (List Nat) :=
  (List.range n).flatMap (fun x => (List.range n).flatMap (fun y =>
    (List.range n).flatMap (fun z => if StrictTriple x y z then [[x,y,z]] else [])))

theorem choose_range_triple (n : Nat) : choose 3 (List.range n)=tripleQueries n := by
  rw [show (3 : Nat)=2+1 by omega,choose_range_first]
  simp_rw [choose_range_above]
  simp only [choose,List.map_flatMap,apply_ite,List.map_cons,List.map_nil]
  unfold tripleQueries
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y hy
  by_cases hxy : x< y
  · simp only [hxy,ite_true]
    apply List.flatMap_congr
    intro z hz
    by_cases hyz : y< z <;> simp [StrictTriple,hxy,hyz]
  · simp [StrictTriple,hxy]

theorem strictTriple_mem_choose (n x y z : Nat) (hx : x< n) (hy : y< n) (hz : z< n)
    (strict : StrictTriple x y z) : [x,y,z]∈choose 3 (List.range n) := by
  rw [choose_range_triple]
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_range.mpr hx,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨y,List.mem_range.mpr hy,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨z,List.mem_range.mpr hz,?_⟩
  simp [strict]

def requestLabels : Fin 3 → Fin 3 → Fin 3 := ![![1,2,0],![0,2,1],![0,1,2]]

def wantedRequest (values : Fin 3 → Nat) (value : Fin 3) : Request Nat :=
  ⟨values (requestLabels value 0),values (requestLabels value 1),values (requestLabels value 2),1⟩

theorem wantedRequest_eq (x y z : Nat) (value : Fin 3) :
    wantedRequest ![x,y,z] value=profileRequest [x,y,z] value := by fin_cases value <;> rfl

theorem request_satisfied_iff (n x y z : Nat) (t : Tree Nat) (valid : onLabels n t)
    (hx : x< n) (hy : y< n) (hz : z< n) (strict : StrictTriple x y z) (value : Fin 3) :
    summarize (queryColor (wantedRequest ![x,y,z] value)) t=.resolved 2 ↔ tag t [x,y,z]=value := by
  have htri := strictTriple_mem_choose n x y z hx hy hz strict
  have hloss := profile_request_loss n (fun _ => value) t valid [x,y,z] htri
  rw [← wantedRequest_eq] at hloss
  have hweight : (wantedRequest ![x,y,z] value).weight=1 := rfl
  by_cases hs : summarize (queryColor (wantedRequest ![x,y,z] value)) t=.resolved 2 <;>
    by_cases ht : tag t [x,y,z]=value <;>
    simp_all [tripleLoss_one]

theorem wanted_witness_iff (n x y z : Nat) (t : Tree Nat) (valid : onLabels n t)
    (hx : x< n) (hy : y< n) (hz : z< n) (strict : StrictTriple x y z) (value : Fin 3) :
    0< TreeWordQuery.witnessCount (wantedRequest ![x,y,z] value).close₁
      (wantedRequest ![x,y,z] value).close₂ (wantedRequest ![x,y,z] value).far t ↔
      tag t [x,y,z]=value := by
  have htri := strictTriple_mem_choose n x y z hx hy hz strict
  have hp := (mem_choose 3 (List.range n) [x,y,z]).mp htri
  have hproper := profileRequest_proper [x,y,z] hp.2 (List.nodup_range.sublist hp.1) value
  have hcover : ∀ a∈[(profileRequest [x,y,z] value).close₁,(profileRequest [x,y,z] value).close₂,
      (profileRequest [x,y,z] value).far],a∈labels t := by
    intro a ha
    apply valid.mem_iff.mpr
    exact hp.1.subset (profileRequest_members [x,y,z] hp.2 value a ha)
  rw [← wantedRequest_eq] at hproper hcover
  exact (TreeWordQuery.request_result t (wantedRequest ![x,y,z] value)
    (nodup_onLabels n t valid) hproper hcover).trans (request_satisfied_iff n x y z t valid hx hy hz strict value)

end QuartetApprox.TreeWordTripleData
