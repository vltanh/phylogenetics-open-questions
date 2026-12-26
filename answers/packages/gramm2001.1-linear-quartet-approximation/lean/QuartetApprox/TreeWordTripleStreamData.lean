module
public import QuartetApprox.TreeWordTripleGuard
@[expose] public section
namespace QuartetApprox.TreeWordTripleStreamData
open TreeWordRelabel (unary)
open TreeWordTripleData (StrictTriple tripleQueries choose_range_triple)
open TreeWordScoreData (mismatchWord)

def thirdValues (n x y : Nat) (data : Profile) : List (Fin 3) :=
  (List.range n).flatMap (fun z => if StrictTriple x y z then [data [x,y,z]] else [])
def thirdWords (n x y : Nat) (t : Tree Nat) (data : Profile) : List Bool :=
  (List.range n).flatMap (fun z => if StrictTriple x y z then mismatchWord t data [x,y,z] else [])
def secondValues (n x : Nat) (data : Profile) : List (Fin 3) :=
  (List.range n).flatMap (fun y => thirdValues n x y data)
def secondWords (n x : Nat) (t : Tree Nat) (data : Profile) : List Bool :=
  (List.range n).flatMap (fun y => thirdWords n x y t data)
def allValues (n : Nat) (data : Profile) : List (Fin 3) :=
  (List.range n).flatMap (fun x => secondValues n x data)
def allWords (n : Nat) (t : Tree Nat) (data : Profile) : List Bool :=
  (List.range n).flatMap (fun x => secondWords n x t data)

theorem allValues_order (n : Nat) (data : Profile) :
    allValues n data=(choose 3 (List.range n)).map data := by
  rw [choose_range_triple]
  simp only [allValues,secondValues,thirdValues,tripleQueries,List.map_flatMap,List.map_cons,List.map_nil,apply_ite]

theorem allWords_score (n : Nat) (t : Tree Nat) (data : Profile) :
    allWords n t data=unary (score 3 n data t) := by
  have hgroups : allWords n t data=(tripleQueries n).flatMap (mismatchWord t data) := by
    simp only [allWords,secondWords,thirdWords,tripleQueries,List.flatMap_assoc]
    apply List.flatMap_congr
    intro x hx
    apply List.flatMap_congr
    intro y hy
    apply List.flatMap_congr
    intro z hz
    by_cases hs : StrictTriple x y z <;> simp [hs]
  rw [hgroups,← choose_range_triple,TreeWordScoreData.flatMap_mismatch]
  rfl

theorem scoreWord_reverse (n : Nat) (t : Tree Nat) (data : Profile) :
    (allWords n t data).reverse=unary (score 3 n data t) := by
  rw [allWords_score]
  exact List.reverse_replicate

end QuartetApprox.TreeWordTripleStreamData
