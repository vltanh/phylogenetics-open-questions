module
public import QuartetApprox.TreeWordScoreQuad
public import QuartetApprox.MachineAnchorChooseOrder
public import QuartetApprox.MachineInput
@[expose] public section
namespace QuartetApprox.TreeWordScoreData
open TreeWordRelabel (unary)
open AnchorInputMachine (StrictQuad)

def mismatchWord (t : Tree Nat) (data : Profile) (q : List Nat) : List Bool :=
  if tag t q != data q then [true] else []

theorem flatMap_mismatch (t : Tree Nat) (data : Profile) (queries : List (List Nat)) :
    queries.flatMap (mismatchWord t data)=
      unary ((queries.filter (fun q => tag t q != data q)).length) := by
  induction queries with
  | nil => simp [unary]
  | cons q qs ih =>
    by_cases hq : tag t q=data q <;>
      simp [mismatchWord,hq,ih,unary,List.replicate_succ]

def fourthValues (n x y z : Nat) (data : Profile) : List (Fin 3) :=
  (List.range n).flatMap (fun w => if StrictQuad x y z w then [data [x,y,z,w]] else [])

def fourthWords (n x y z : Nat) (t : Tree Nat) (data : Profile) : List Bool :=
  (List.range n).flatMap (fun w => if StrictQuad x y z w then mismatchWord t data [x,y,z,w] else [])

def thirdValues (n x y : Nat) (data : Profile) : List (Fin 3) :=
  (List.range n).flatMap (fun z => fourthValues n x y z data)
def thirdWords (n x y : Nat) (t : Tree Nat) (data : Profile) : List Bool :=
  (List.range n).flatMap (fun z => fourthWords n x y z t data)

def secondValues (n x : Nat) (data : Profile) : List (Fin 3) :=
  (List.range n).flatMap (fun y => thirdValues n x y data)
def secondWords (n x : Nat) (t : Tree Nat) (data : Profile) : List Bool :=
  (List.range n).flatMap (fun y => thirdWords n x y t data)

def allValues (n : Nat) (data : Profile) : List (Fin 3) :=
  (List.range n).flatMap (fun x => secondValues n x data)
def allWords (n : Nat) (t : Tree Nat) (data : Profile) : List Bool :=
  (List.range n).flatMap (fun x => secondWords n x t data)

/-- The literal data stream is grouped in exactly the source choose4 order. -/
theorem allValues_order (n : Nat) (data : Profile) :
    allValues n data=(choose 4 (List.range n)).map data := by
  rw [AnchorInputMachine.choose_range_quad]
  simp only [allValues,secondValues,thirdValues,fourthValues,AnchorInputMachine.quadQueries,
    List.map_flatMap,List.map_cons,List.map_nil,apply_ite]

/-- Summing actual disagreement bits in those same loops returns precisely
the original score, encoded as unary true bits. -/
theorem allWords_score (n : Nat) (t : Tree Nat) (data : Profile) :
    allWords n t data=unary (score 4 n data t) := by
  have hgroups : allWords n t data=(AnchorInputMachine.quadQueries n).flatMap (mismatchWord t data) := by
    simp only [allWords,secondWords,thirdWords,fourthWords,AnchorInputMachine.quadQueries,
      List.flatMap_assoc]
    apply List.flatMap_congr
    intro x hx
    apply List.flatMap_congr
    intro y hy
    apply List.flatMap_congr
    intro z hz
    apply List.flatMap_congr
    intro w hw
    by_cases hs : StrictQuad x y z w <;> simp [hs]
  rw [hgroups,← AnchorInputMachine.choose_range_quad,flatMap_mismatch]
  rfl

theorem scoreWord_reverse (n : Nat) (t : Tree Nat) (data : Profile) :
    (allWords n t data).reverse=unary (score 4 n data t) := by
  rw [allWords_score]
  exact List.reverse_replicate

end QuartetApprox.TreeWordScoreData
