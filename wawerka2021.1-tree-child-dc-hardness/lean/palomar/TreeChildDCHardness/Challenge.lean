import Mathlib

/-! Concrete finite objects for the three-terminal-cut reduction.

Every cost below is the signed integer cost of Wawerka et al., equation (1).
The gene tree may have repeated labels; the species network has one leaf per
taxon. No graph-to-objective identity is an assumption of these definitions.
-/

namespace TreeChildDCHardness

inductive BTree (α : Type) where
  | leaf : α → BTree α
  | fork : BTree α → BTree α → BTree α
  deriving DecidableEq, Repr

namespace BTree

def map (f : α → β) : BTree α → BTree β
  | .leaf a => .leaf (f a)
  | .fork t u => .fork (map f t) (map f u)

def leaves : BTree α → List α
  | .leaf a => [a]
  | .fork t u => leaves t ++ leaves u

def edges : BTree α → ℕ
  | .leaf _ => 0
  | .fork t u => edges t + edges u + 2

def spine : List (BTree α) → BTree α → BTree α
  | [], z => z
  | t :: ts, z => .fork t (spine ts z)

inductive At : BTree α → List Bool → α → Prop where
  | leaf (a : α) : At (.leaf a) [] a
  | left {t u : BTree α} {p : List Bool} {a : α} :
      At t p a → At (.fork t u) (false :: p) a
  | right {t u : BTree α} {p : List Bool} {a : α} :
      At u p a → At (.fork t u) (true :: p) a

end BTree

inductive Taxon (n L : ℕ) where
  | outgroup
  | anchor : Fin 3 → Taxon n L
  | tail : Fin 3 → Taxon n L
  | stemLeaf : Fin 3 → Fin L → Taxon n L
  | portLeaf : Fin 3 → Fin n → Taxon n L
  | side : Fin n → Taxon n L
  | variable : Fin n → Taxon n L
  deriving DecidableEq, Fintype, Repr

inductive Vertex (n L : ℕ) where
  | root
  | hub
  | splitHub
  | stem : Fin 3 → Fin L → Vertex n L
  | core : Fin 3 → Fin (n + 1) → Vertex n L
  | port : Fin 3 → Fin n → Vertex n L
  | firstRetic : Fin n → Vertex n L
  | split : Fin n → Vertex n L
  | secondRetic : Fin n → Vertex n L
  | leaf : Taxon n L → Vertex n L
  deriving DecidableEq, Fintype, Repr

abbrev Label (n : ℕ) := Fin n ⊕ Fin 3
abbrev Switching (n : ℕ) := Fin n → Bool × Bool
abbrev Coloring (n : ℕ) := Fin n → Fin 3

def abArm (s : Switching n) (j : Fin n) : Fin 3 :=
  if (s j).1 then 1 else 0

def variableArm (s : Switching n) (j : Fin n) : Fin 3 :=
  if (s j).2 then 2 else abArm s j

def color (s : Switching n) : Label n → Fin 3
  | .inl j => variableArm s j
  | .inr a => a

def colorOf (c : Coloring n) : Label n → Fin 3
  | .inl j => c j
  | .inr a => a

def liftColoring (c : Coloring n) : Switching n :=
  fun j => (decide (c j = 1), decide (c j = 2))

def taxonOf : Label n → Taxon n L
  | .inl j => .variable j
  | .inr a => .anchor a

def armBase (a : Fin 3) : ℕ := if a = 0 then 2 else 3

def armWord (a : Fin 3) : List Bool :=
  if a = 0 then [true, false]
  else if a = 1 then [true, true, false]
  else [true, true, true]

def stemStart (a : Fin 3) : Vertex n L :=
  if h : 0 < L then .stem a ⟨0, h⟩ else .core a 0

def stemNext (a : Fin 3) (i : Fin L) : Vertex n L :=
  if h : i.val + 1 < L then .stem a ⟨i.val + 1, h⟩ else .core a 0

def children : Vertex n L → List (Vertex n L)
  | .root => [.leaf .outgroup, .hub]
  | .hub => [stemStart 0, .splitHub]
  | .splitHub => [stemStart 1, stemStart 2]
  | .stem a i => [.leaf (.stemLeaf a i), stemNext a i]
  | .core a j =>
      if h : j.val < n then
        [.port a ⟨j.val, h⟩, .core a ⟨j.val + 1, by omega⟩]
      else [.leaf (.anchor a), .leaf (.tail a)]
  | .port a j =>
      [.leaf (.portLeaf a j), if a = 2 then .secondRetic j else .firstRetic j]
  | .firstRetic j => [.split j]
  | .split j => [.leaf (.side j), .secondRetic j]
  | .secondRetic j => [.leaf (.variable j)]
  | .leaf _ => []

def Arc (u v : Vertex n L) : Prop := v ∈ children u

def chosenParent (s : Switching n) : Vertex n L → Option (Vertex n L)
  | .root => none
  | .hub => some .root
  | .splitHub => some .hub
  | .stem a i =>
      if h : i.val = 0 then some (if a = 0 then .hub else .splitHub)
      else some (.stem a ⟨i.val - 1, by omega⟩)
  | .core a j =>
      if h : j.val = 0 then
        if hL : 0 < L then some (.stem a ⟨L - 1, by omega⟩)
        else some (if a = 0 then .hub else .splitHub)
      else some (.core a ⟨j.val - 1, by omega⟩)
  | .port a j => some (.core a ⟨j.val, by omega⟩)
  | .firstRetic j => some (.port (abArm s j) j)
  | .split j => some (.firstRetic j)
  | .secondRetic j =>
      some (if (s j).2 then .port 2 j else .split j)
  | .leaf x =>
      match x with
      | .outgroup => some .root
      | .anchor a => some (.core a ⟨n, by omega⟩)
      | .tail a => some (.core a ⟨n, by omega⟩)
      | .stemLeaf a i => some (.stem a i)
      | .portLeaf a j => some (.port a j)
      | .side j => some (.split j)
      | .variable j => some (.secondRetic j)

def keptChildren (s : Switching n) (u : Vertex n L) : List (Vertex n L) :=
  (children u).filter (fun v => chosenParent s v = some u)

def isRetic : Vertex n L → Bool
  | .firstRetic _ | .secondRetic _ => true
  | _ => false

def isLeaf : Vertex n L → Bool
  | .leaf _ => true
  | _ => false

def parents (v : Vertex n L) : List (Vertex n L) :=
  match v with
  | .firstRetic j => [.port 0 j, .port 1 j]
  | .secondRetic j => [.split j, .port 2 j]
  | _ => (chosenParent (fun _ => (false,false)) v).toList

def BinaryTreeChild : Prop :=
  (∀ u v : Vertex n L, Arc u v ↔ u ∈ parents v) ∧
  (∀ v : Vertex n L, (children v).Nodup ∧ (parents v).Nodup) ∧
  (∀ v : Vertex n L,
    if v = .root then (parents v).length = 0 ∧ (children v).length = 2
    else if isLeaf v then (parents v).length = 1 ∧ (children v).length = 0
    else if isRetic v then (parents v).length = 2 ∧ (children v).length = 1
    else (parents v).length = 1 ∧ (children v).length = 2) ∧
  (∀ v : Vertex n L, isLeaf v = false →
    ∃ w ∈ children v, (parents w).length = 1)

def time : Vertex n L → ℕ
  | .root => 0
  | .hub => 1
  | .splitHub => 2
  | .stem _ i => 3 + i.val
  | .core _ j => 3 + L + j.val
  | .port a _ => if a = 2 then L + n + 5 else L + n + 4
  | .firstRetic _ => L + n + 4
  | .split _ | .secondRetic _ => L + n + 5
  | .leaf _ => L + n + 6

def rank (v : Vertex n L) : ℕ := 2 * time v + if isRetic v then 1 else 0

def portSelected (s : Switching n) (a : Fin 3) (j : Fin n) : Bool :=
  if a = 2 then (s j).2 else decide (a = abArm s j)

def portTree (s : Switching n) (a : Fin 3) (j : Fin n) : BTree (Taxon n L) :=
  if a = 2 then
    if (s j).2 then .fork (.leaf (.portLeaf a j)) (.leaf (.variable j))
    else .leaf (.portLeaf a j)
  else if a = abArm s j then
    .fork (.leaf (.portLeaf a j))
      (if (s j).2 then .leaf (.side j)
       else .fork (.leaf (.side j)) (.leaf (.variable j)))
  else .leaf (.portLeaf a j)

def coreTree (s : Switching n) (a : Fin 3) (j : Fin (n + 1)) : BTree (Taxon n L) :=
  BTree.spine
    ((List.ofFn (fun k : Fin n => portTree s a k)).drop j.val)
    (.fork (.leaf (.anchor a)) (.leaf (.tail a)))

def armTree (s : Switching n) (a : Fin 3) : BTree (Taxon n L) :=
  BTree.spine (List.ofFn (fun i : Fin L => .leaf (.stemLeaf a i))) (coreTree s a 0)

def displayedTree (s : Switching n) : BTree (Taxon n L) :=
  .fork (.leaf .outgroup) (.fork (armTree s 0) (.fork (armTree s 1) (armTree s 2)))

def expansion (s : Switching n) : Vertex n L → BTree (Taxon n L)
  | .root => displayedTree s
  | .hub => .fork (armTree s 0) (.fork (armTree s 1) (armTree s 2))
  | .splitHub => .fork (armTree s 1) (armTree s 2)
  | .stem a i =>
      BTree.spine
        ((List.ofFn (fun k : Fin L => .leaf (.stemLeaf a k))).drop i.val)
        (coreTree s a 0)
  | .core a j => coreTree s a j
  | .port a j => portTree s a j
  | .firstRetic j | .split j =>
      if (s j).2 then .leaf (.side j)
      else .fork (.leaf (.side j)) (.leaf (.variable j))
  | .secondRetic j => .leaf (.variable j)
  | .leaf x => .leaf x

def InternalDisplay (s : Switching n) (F : Vertex n L → BTree (Taxon n L))
    (v : Vertex n L) : Prop :=
  match keptChildren s v with
    | [a] => F v = F a
    | [a,b] => F v = .fork (F a) (F b)
    | _ => False

/-- Local unrolling equations after selecting incoming reticulation edges and
    suppressing unary vertices. Together with `rank` they certify a display. -/
def LocalDisplay (s : Switching n) (F : Vertex n L → BTree (Taxon n L)) : Prop :=
  ∀ v, match v with
  | .leaf x => F v = .leaf x
  | _ => InternalDisplay s F v

def leafPath (s : Switching n) : Taxon n L → List Bool
  | .outgroup => [false]
  | .anchor a => armWord a ++ List.replicate (L + n) true ++ [false]
  | .tail a => armWord a ++ List.replicate (L + n) true ++ [true]
  | .stemLeaf a i => armWord a ++ List.replicate i.val true ++ [false]
  | .portLeaf a j =>
      armWord a ++ List.replicate (L + j.val) true ++
        (if portSelected s a j then [false,false] else [false])
  | .side j =>
      armWord (abArm s j) ++ List.replicate (L + j.val) true ++
        (if (s j).2 then [false,true] else [false,true,false])
  | .variable j =>
      if (s j).2 then
        armWord 2 ++ List.replicate (L + j.val) true ++ [false,true]
      else
        armWord (abArm s j) ++ List.replicate (L + j.val) true ++ [false,true,true]

def baseDepth : Taxon n L → ℕ
  | .outgroup => 1
  | .anchor a | .tail a => armBase a + L + n + 1
  | .stemLeaf a i => armBase a + i.val + 1
  | .portLeaf a j => armBase a + L + j.val + 1
  | .side j => L + j.val + 4
  | .variable j => L + j.val + 5

def extraDepth (s : Switching n) : Taxon n L → ℕ
  | .portLeaf a j => if portSelected s a j then 1 else 0
  | .side j => (if (s j).1 then 1 else 0) + (if (s j).2 then 0 else 1)
  | .variable j => if (s j).1 && !(s j).2 then 1 else 0
  | _ => 0

def commonPrefix : List Bool → List Bool → List Bool
  | a :: as, b :: bs => if a = b then a :: commonPrefix as bs else []
  | _, _ => []

def lcaDepth (s : Switching n) (u v : Label n) : ℕ :=
  (commonPrefix (leafPath (L := L) s (taxonOf u))
    (leafPath s (taxonOf v))).length

namespace BTree

def rootPath : BTree (List Bool) → List Bool
  | .leaf p => p
  | .fork t u => commonPrefix (rootPath t) (rootPath u)

def dc : BTree (List Bool) → ℤ
  | .leaf _ => 0
  | .fork t u =>
      dc t + dc u + (rootPath t).length + (rootPath u).length
      - 2 * (commonPrefix (rootPath t) (rootPath u)).length - 2

def leafDepthSum : BTree (List Bool) → ℕ
  | .leaf p => p.length
  | .fork t u => leafDepthSum t + leafDepthSum u

def internalDepthSum : BTree (List Bool) → ℕ
  | .leaf _ => 0
  | .fork t u =>
      internalDepthSum t + internalDepthSum u + (rootPath (.fork t u)).length

end BTree

def nonOutgroupTaxa : List (Taxon n L) :=
  List.ofFn Taxon.anchor ++ List.ofFn Taxon.tail ++
  (List.ofFn fun a : Fin 3 => List.ofFn fun i : Fin L => Taxon.stemLeaf a i).flatten ++
  (List.ofFn fun a : Fin 3 => List.ofFn fun j : Fin n => Taxon.portLeaf a j).flatten ++
  List.ofFn Taxon.side ++ List.ofFn Taxon.variable

def edgeGadget (e : Label n × Label n) : BTree (Taxon n L) :=
  .fork (.fork (.leaf (taxonOf e.1)) (.leaf (taxonOf e.2))) (.leaf .outgroup)

def coverGadget (x : Taxon n L) : BTree (Taxon n L) :=
  .fork (.leaf x) (.leaf .outgroup)

/-- The final anchor-0 gadget makes the joining operation total. The coverage
    list omits anchor 0 so that every non-outgroup taxon has one coverage copy. -/
def coverRest : List (Taxon n L) := nonOutgroupTaxa.erase (.anchor 0)

def geneTree (es : List (Label n × Label n)) : BTree (Taxon n L) :=
  BTree.spine (es.map edgeGadget ++ coverRest.map coverGadget)
    (coverGadget (.anchor 0))

def cost (s : Switching n) (es : List (Label n × Label n)) : ℤ :=
  BTree.dc ((geneTree (L := L) es).map (leafPath s))

def baseOffset (es : List (Label n × Label n)) : ℤ :=
  ((es.map fun e => baseDepth (L := L) (taxonOf e.1) +
      baseDepth (taxonOf e.2) + 1).sum : ℕ) +
  ((nonOutgroupTaxa (n := n) (L := L)).map fun x => baseDepth x + 1).sum
  - (geneTree (L := L) es).edges

def delta (s : Switching n) (es : List (Label n × Label n)) : ℕ :=
  (es.map fun e => extraDepth s (taxonOf (L := L) e.1) +
      extraDepth s (taxonOf e.2)).sum +
  ((nonOutgroupTaxa (n := n) (L := L)).map (extraDepth s)).sum

def uncut (s : Switching n) (es : List (Label n × Label n)) : ℕ :=
  (es.filter fun e => color s e.1 = color s e.2).length

def cut (c : Coloring n) (es : List (Label n × Label n)) : ℕ :=
  (es.filter fun e => colorOf c e.1 ≠ colorOf c e.2).length

def errorBound (n m : ℕ) : ℕ := 2*m + 4*n
def armLength (n m : ℕ) : ℕ := m*(n+6) + errorBound n m + 3

def threshold (es : List (Label n × Label n)) (k : ℕ) : ℤ :=
  baseOffset (L := armLength n es.length) es + errorBound n es.length
  - (armLength n es.length : ℤ) * (es.length - k : ℤ)

def ThreeTerminalCut (es : List (Label n × Label n)) (k : ℕ) : Prop :=
  ∃ c : Coloring n, cut c es ≤ k

def ConstructedODT (es : List (Label n × Label n)) (k : ℕ) : Prop :=
  ∃ s : Switching n,
    cost (L := armLength n es.length) s es ≤ threshold es k

end TreeChildDCHardness

namespace TreeChildDCHardnessChallenge

open TreeChildDCHardness
open scoped BigOperators

theorem network_binary_tree_child : BinaryTreeChild (n := n) (L := L) := by
  sorry

theorem root_reaches (s : Switching n) (v : Vertex n L) :
    Relation.ReflTransGen Arc Vertex.root v := by
  sorry

theorem network_acyclic (v : Vertex n L) : ¬ Relation.TransGen Arc v v := by
  sorry

theorem temporal_on_arc {u v : Vertex n L} (h : Arc u v) :
    if isRetic v then time u = time v else time u < time v := by
  sorry

theorem normal_parent_condition {r : Vertex n L} (hr : isRetic r = true)
    {u v : Vertex n L} (hu : Arc u r) (hv : Arc v r) (hne : u ≠ v) :
    ¬ Relation.TransGen Arc u v ∧ ¬ Relation.TransGen Arc v u := by
  sorry

theorem arc_not_shortcut {u v w : Vertex n L}
    (huv : Arc u v) (huw : Arc u w) (hwv : Relation.TransGen Arc w v) : False := by
  sorry

theorem all_leaves_contemporaneous (x : Taxon n L) :
    time (Vertex.leaf x) = L + n + 6 := by
  sorry

theorem reticulation_count :
    Fintype.card {v : Vertex n L // isRetic v = true} = 2*n := by
  sorry

theorem local_display (s : Switching n) : LocalDisplay (L := L) s (expansion s) := by
  sorry

theorem local_display_unique (s : Switching n)
    (F G : Vertex n L → BTree (Taxon n L))
    (hF : LocalDisplay s F) (hG : LocalDisplay s G) : F = G := by
  sorry

theorem leafPath_realized (s : Switching n) (x : Taxon n L) :
    BTree.At (displayedTree s) (leafPath s x) x := by
  sorry

theorem displayed_tree_unique_labels (s : Switching n) :
    (displayedTree (L := L) s).leaves.Nodup := by
  sorry

theorem leaf_depth_identity (s : Switching n) (x : Taxon n L) :
    (leafPath s x).length = baseDepth x + extraDepth s x := by
  sorry

theorem exact_cost_identity (s : Switching n) (es : List (Label n × Label n)) :
    cost (L := L) s es = baseOffset es + delta s es -
      ((es.map fun e => lcaDepth (L := L) s e.1 e.2).sum : ℕ) := by
  sorry

theorem delta_bound (s : Switching n) (es : List (Label n × Label n)) :
    delta (L := L) s es ≤ errorBound n es.length := by
  sorry

theorem lca_sum_bounds (s : Switching n) (es : List (Label n × Label n)) :
    L * uncut s es ≤ (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ∧
    (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ≤
      L * uncut s es + es.length*(n+6) := by
  sorry

theorem threshold_gap (s : Switching n) (es : List (Label n × Label n))
    (k : ℕ) (hk : k ≤ es.length) :
    (cut (variableArm s) es ≤ k →
      cost (L := armLength n es.length) s es ≤ threshold es k) ∧
    (k < cut (variableArm s) es →
      threshold es k + 3 ≤ cost (L := armLength n es.length) s es) := by
  sorry

theorem switching_threshold_iff (s : Switching n)
    (es : List (Label n × Label n)) (k : ℕ) (hk : k ≤ es.length) :
    cost (L := armLength n es.length) s es ≤ threshold es k ↔
      cut (variableArm s) es ≤ k := by
  sorry

theorem reduction_iff (es : List (Label n × Label n)) (k : ℕ)
    (hk : k ≤ es.length) :
    ThreeTerminalCut es k ↔ ConstructedODT es k := by
  sorry

theorem every_species_in_gene (es : List (Label n × Label n)) (x : Taxon n L) :
    x ∈ (geneTree (L := L) es).leaves := by
  sorry

theorem polynomial_output_counts (es : List (Label n × Label n)) :
    Fintype.card (Vertex n (armLength n es.length)) =
      6*n*es.length+48*es.length+38*n+31 ∧
    Fintype.card (Taxon n (armLength n es.length)) =
      3*n*es.length+24*es.length+17*n+16 ∧
    (geneTree (L := armLength n es.length) es).leaves.length =
      6*n*es.length+51*es.length+34*n+30 := by
  sorry

theorem nonnegative_threshold (es : List (Label n × Label n)) (k : ℕ) :
    0 ≤ threshold es k := by
  sorry

theorem taxa_card : Fintype.card (Taxon n L) = 7+3*L+5*n := by
  sorry

theorem vertices_card : Fintype.card (Vertex n L) = 13+6*L+14*n := by
  sorry

theorem gene_edges_count (es : List (Label n × Label n)) :
    (geneTree (L := L) es).edges = 6*es.length+22+12*L+20*n := by
  sorry

theorem coloring_lift_surjective (c : Coloring n) : variableArm (liftColoring c) = c := by
  sorry

end TreeChildDCHardnessChallenge
