module

public import Bicomb.ShapeDirection

@[expose] public noncomputable section

namespace Bicomb.Lift
open Form
open scoped Classical

def C₂ := node leaf leaf
def C₃ := node leaf C₂
def C₄ := node leaf C₃
def C₆ := node leaf (node leaf C₄)
def B := node C₂ C₂
def L := node leaf
def M := node C₂
def N := node C₃

/-- An eight-leaf direction on which quartet deletion survives singleton and pair tests. -/
def witness : Direction :=
  [(2,L (L (L (L B)))), (-4,L (M (L B))), (-2,L (M (M C₃))),
   (4,L (N B)), (-4,M C₆), (2,M (L (M C₃))), (10,M (M C₄)), (-1,M (M B)),
   (-8,M (N C₃)), (4,N (M C₃)), (-2,node C₄ B), (-1,node B B)]

theorem witness_total (x : Labels) (hx : x.card = 8) :
    mass (signed witness) x (fun _ => True) = 0 := by
  rw [signed_total _ x 8 hx]
  norm_num [witness,L,M,N,B,C₂,C₃,C₄,C₆,size]

set_option maxHeartbeats 1600000 in
theorem witness_one (x : Labels) (t : Hierarchy) : derivative 1 witness x t = 0 := by
  norm_num [witness,derivative,L,M,N,B,C₂,C₃,C₄,C₆,size,prune,link,eval]
  ring

set_option maxHeartbeats 1600000 in
theorem witness_pair (x : Labels) (t : Hierarchy) : derivative 2 witness x t = 0 := by
  norm_num [witness,derivative,L,M,N,B,C₂,C₃,C₄,C₆,size,prune,link,eval]
  ring

set_option maxHeartbeats 1600000 in
theorem witness_four (x : Labels) (t : Hierarchy) : derivative 4 witness x t = B.count x t := by
  norm_num [witness,derivative,L,M,N,B,C₂,C₃,C₄,C₆,size,prune,link,eval]
  ring

theorem B_count : B.count quartetLabels balanced = 8 := by
  have hl := Binary.node (Binary.leaf 0) (Binary.leaf 1) (by decide)
  have hr := Binary.node (Binary.leaf 2) (Binary.leaf 3) (by decide)
  have e := count_node C₂ C₂ hl hr (by decide)
  rw [show ({0} ∪ {1} : Labels) ∪ ({2} ∪ {3}) = quartetLabels by decide,
    show fork ({0} ∪ {1}) ({2} ∪ {3}) (fork {0} {1} {{0}} {{1}})
      (fork {2} {3} {{2}} {{3}}) = balanced by decide] at e
  have pair (i j : ℕ) (h : i ≠ j) :
      C₂.count ({i} ∪ {j}) (fork {i} {j} {{i}} {{j}}) = 2 := by
    rw [C₂,count_node _ _ (Binary.leaf i) (Binary.leaf j) (by simp [h])]
    norm_num [count,Binary.leaf]
  rw [B,e,pair 0 1 (by decide),pair 2 3 (by decide)]
  norm_num

end Bicomb.Lift
