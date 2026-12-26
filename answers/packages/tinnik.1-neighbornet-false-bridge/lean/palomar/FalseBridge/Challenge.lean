import Mathlib

/-! Independent Challenge: literal model definitions only;
target proofs are intentionally open. -/
-- BEGIN SHARED DEFINITIONS

/-! Literal finite definitions for the counterexample. No target statements,
proof admissions, or continuous-time process axioms occur in this file. -/

namespace FalseBridge

open scoped BigOperators

abbrev Law := Fin 3 → ℚ
abbrev Location := Fin 4 → ℕ
abbrev Distance := ℕ → ℕ → ℚ

def arcs : List (ℕ × ℕ) :=
  [(10,8),(10,9),(8,6),(8,7),(6,0),(6,1),(7,12),(12,2),
   (9,11),(12,11),(11,14),(14,4),(13,5),(14,13),(7,16),
   (16,3),(9,15),(15,13),(16,15)]

def age (v : ℕ) : ℕ :=
  [0,0,0,0,0,0,1,5,6,5,7,3,4,1,2,2,4].getD v 0

def parentChoices : ℕ → List (ℕ × ℚ)
  | 0 | 1 => [(6,1)]
  | 2 => [(12,1)]
  | 3 => [(16,1)]
  | 4 => [(14,1)]
  | 5 => [(13,1)]
  | 6 | 7 => [(8,1)]
  | 8 | 9 => [(10,1)]
  | 11 => [(9,1/4),(12,3/4)]
  | 12 | 16 => [(7,1)]
  | 13 => [(14,1/3),(15,2/3)]
  | 14 => [(11,1)]
  | 15 => [(9,1/2),(16,1/2)]
  | _ => []

/-- The arguments are child, parent, opposite the direction in `arcs`. -/
def survival (v p : ℕ) : ℚ :=
  if v = 7 ∧ p = 8 then 1/4
  else if (v = 12 ∧ p = 7) ∨ (v = 14 ∧ p = 11) then 7/8
  else 1/2

def vertexOrder : List ℕ :=
  [0,1,2,3,4,5,6,13,14,15,11,12,16,7,9,8]

def indegree (v : ℕ) : ℕ := (arcs.filter fun e => e.2 == v).length
def outdegree (v : ℕ) : ℕ := (arcs.filter fun e => e.1 == v).length

def neighbors (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  es.flatMap fun e => if e.1 = v then [e.2]
    else if e.2 = v then [e.1] else []

def flood : ℕ → List (ℕ × ℕ) → List ℕ → List ℕ
  | 0, _, seen => seen
  | n+1, es, seen =>
      flood n es ((seen ++ seen.flatMap (neighbors es)).eraseDups)

def without (e : ℕ × ℕ) : List (ℕ × ℕ) := arcs.filter (· != e)
def isBridge (e : ℕ × ℕ) : Bool := !(flood 17 (without e) [e.1]).contains e.2
def leafSide (e : ℕ × ℕ) : List ℕ :=
  (List.range 6).filter fun v => (flood 17 (without e) [e.1]).contains v
def internalBridgeSides : List (List ℕ) :=
  (arcs.filter fun e => isBridge e && decide (1 < (leafSide e).length ∧
      (leafSide e).length < 5)).map leafSide

def quartetList : List Location :=
  [![0,1,2,3], ![0,1,2,4], ![0,1,2,5], ![0,1,3,4],
   ![0,1,3,5], ![0,1,4,5], ![0,2,3,4], ![0,2,3,5],
   ![0,2,4,5], ![0,3,4,5], ![1,2,3,4], ![1,2,3,5],
   ![1,2,4,5], ![1,3,4,5], ![2,3,4,5]]
def quartet (q : Fin 15) : Location := quartetList.getD q.val ![0,1,2,3]

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ pairs as

def pairClass (i j : Fin 4) : Fin 3 :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) then 0
  else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then 1
  else 2

def assignments : List (Fin 4) → List (ℕ × ℚ) →
    List (List (Fin 4 × ℕ) × ℚ)
  | [], _ => [([],1)]
  | i :: is, ps => ps.flatMap fun pw =>
      (assignments is ps).map fun aw => ((i,pw.1)::aw.1,pw.2*aw.2)

structure Pending where
  loc : Location
  mass : ℚ

structure Experiment where
  pending : List Pending
  resolved : Law

def addLaw (a b : Law) : Law := fun i => a i + b i
def zeroLaw : Law := fun _ => 0

def allocated (s : Location) (a : List (Fin 4 × ℕ)) : Location := fun i =>
  match a.find? (fun z => z.1 == i) with
  | some z => z.2
  | none => s i

/-- Absorb at a first merger on one population edge. Unresolved mass is
multiplied by y^(k choose 2); conditional first pairs are uniform. -/
def edgeStep (v p : ℕ) (group : List (Fin 4)) (acc : ℚ × Law) : ℚ × Law :=
  let ps := pairs group
  let stay := survival v p ^ ps.length
  let perPair := acc.1 * (1-stay) / (ps.length : ℚ)
  let increment : Law := fun j =>
    ((ps.filter fun ij => decide (pairClass ij.1 ij.2 = j)).length : ℚ) * perPair
  (acc.1*stay, addLaw acc.2 increment)

def allocationStep (v : ℕ) (s : Pending)
    (a : List (Fin 4 × ℕ) × ℚ) : Pending × Law :=
  let acc := (parentChoices v).foldl (fun acc pw =>
    edgeStep v pw.1 ((a.1.filter fun z => z.2 == pw.1).map Prod.fst) acc)
    (s.mass*a.2, zeroLaw)
  (⟨allocated s.loc a.1, acc.1⟩, acc.2)

def vertexStep (v : ℕ) (ex : Experiment) : Experiment :=
  ex.pending.foldl (fun out s =>
    let active := (List.finRange 4).filter fun i => s.loc i == v
    let options := (assignments active (parentChoices v)).map (allocationStep v s)
    { pending := out.pending ++ options.map Prod.fst
      resolved := options.foldl (fun r z => addLaw r z.2) out.resolved })
    { pending := [], resolved := ex.resolved }

def experiment (q : Location) : Experiment :=
  vertexOrder.foldl (fun ex v => vertexStep v ex)
    { pending := [⟨q,1⟩], resolved := zeroLaw }

def cf (q : Fin 15) : Law :=
  let ex := experiment (quartet q)
  let rest := (ex.pending.map Pending.mass).sum
  fun j => ex.resolved j + rest/3

def cfTable : Fin 15 → Law :=
  ![![11/12,1/24,1/24], ![331/384,53/768,53/768],
    ![313/384,71/768,71/768], ![41/48,7/96,7/96],
    ![119/144,25/288,25/288], ![20101/24576,4475/49152,4475/49152],
    ![23/96,1/3,41/96], ![95/288,7/36,137/288],
    ![703/2048,1009/4096,1681/4096],
    ![2941/9216,6371/18432,6179/18432],
    ![23/96,1/3,41/96], ![95/288,7/36,137/288],
    ![703/2048,1009/4096,1681/4096],
    ![2941/9216,6371/18432,6179/18432],
    ![7445/18432,14923/36864,7051/36864]]

def minimumIndex (q : Fin 15) : Fin 3 :=
  ![1,1,1,1,1,1,0,1,1,0,0,1,1,0,2] q

def selectedParent (s : Fin 8) (v : ℕ) : ℕ :=
  if v = 11 then if s.val % 2 = 0 then 9 else 12
  else if v = 13 then if (s.val / 2) % 2 = 0 then 14 else 15
  else if v = 15 then if (s.val / 4) % 2 = 0 then 9 else 16
  else ((parentChoices v).headD (10,1)).1

def ancestors : ℕ → Fin 8 → ℕ → List ℕ
  | 0, _, v => [v]
  | k+1, s, v => if v = 10 then [10]
      else v :: ancestors k s (selectedParent s v)

def treeDistance (s : Fin 8) (a b : ℕ) : ℕ :=
  let pa := ancestors 17 s a
  let pb := ancestors 17 s b
  let meet := (pa.find? fun v => pb.contains v).getD 10
  pa.idxOf meet + pb.idxOf meet

def treeSums (s : Fin 8) (q : Fin 15) : Fin 3 → ℕ :=
  let x := quartet q
  ![treeDistance s (x 0) (x 1) + treeDistance s (x 2) (x 3),
    treeDistance s (x 0) (x 2) + treeDistance s (x 1) (x 3),
    treeDistance s (x 0) (x 3) + treeDistance s (x 1) (x 2)]

def displayedIndex (s : Fin 8) (q : Fin 15) : Fin 3 :=
  if treeSums s q 0 < treeSums s q 1 then 0
  else if treeSums s q 1 < treeSums s q 2 then 1 else 2

def displayed (q : Fin 15) : Finset (Fin 3) :=
  Finset.univ.image fun s : Fin 8 => displayedIndex s q

def expectedDisplayed (q : Fin 15) : Finset (Fin 3) :=
  if q.val < 6 then {0}
  else if q.val = 6 ∨ q.val = 10 then {1,2}
  else if q.val = 14 then {0,1} else {0,1,2}

def sameSide (q : Fin 15) (z : Fin 3) (a b : ℕ) : Bool :=
  let x := quartet q
  let side := if z = 0 then [x 0,x 1]
    else if z = 1 then [x 0,x 2] else [x 0,x 3]
  side.contains a == side.contains b

def quartetScore (q : Fin 15) (a b : ℕ) : ℚ :=
  if q.val < 6 then if sameSide q 0 a b then 0 else 2
  else if sameSide q (minimumIndex q) a b then 2 else 1

def nqDistance (a b : Fin 6) : ℚ :=
  if a = b then 0 else 8 +
    ((List.finRange 15).filter fun q =>
      ((List.finRange 4).map (quartet q)).contains a.val &&
      ((List.finRange 4).map (quartet q)).contains b.val).foldl
      (fun total q => total + quartetScore q a.val b.val) 0

def distanceTable : Fin 6 → Fin 6 → ℚ :=
  ![![0,8,18,19,18,17], ![8,0,18,19,18,17],
    ![18,18,0,13,13,18], ![19,19,13,0,16,13],
    ![18,18,13,16,0,15], ![17,17,18,13,15,0]]

def d0 : Distance := fun a b => distanceTable ⟨a%6,Nat.mod_lt _ (by decide)⟩
    ⟨b%6,Nat.mod_lt _ (by decide)⟩

def average (d : Distance) (a b : List ℕ) : ℚ :=
  (a.flatMap fun x => b.map fun y => d x y).sum / (a.length*b.length : ℕ)

def clusterScore (cs : List (List ℕ)) (d : Distance) (i j : ℕ) : ℚ :=
  let a := cs.getD i []
  let b := cs.getD j []
  ((cs.length : ℚ)-2)*average d a b -
    ((List.range cs.length).filter (· != i)).foldl
      (fun t k => t + average d a (cs.getD k [])) 0 -
    ((List.range cs.length).filter (· != j)).foldl
      (fun t k => t + average d b (cs.getD k [])) 0

def chooseMin {α : Type} (score : α → ℚ) (fallback : α) (xs : List α) : α :=
  match xs with
  | [] => fallback
  | a :: as => as.foldl (fun best x => if score x < score best then x else best) a

def chosenClusters (cs : List (List ℕ)) (d : Distance) : ℕ × ℕ :=
  chooseMin (fun ij => clusterScore cs d ij.1 ij.2) (0,0) (pairs (List.range cs.length))

def endpointScore (cs : List (List ℕ)) (d : Distance) (i j x y : ℕ) : ℚ :=
  let a := cs.getD i []
  let b := cs.getD j []
  let other := ((List.range cs.length).filter fun k => decide (k ≠ i ∧ k ≠ j)).map
    fun k => cs.getD k []
  let row := fun z => (other.map fun c => average d [z] c).sum +
    (((a++b).filter (· != z)).map fun w => d z w).sum
  ((cs.length : ℚ) + (a.length : ℚ) + (b.length : ℚ) - 4)*d x y - row x - row y

def insertSorted {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertSorted le a bs

def sorted {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: as => insertSorted le a (sorted le as)

def chosenEndpoints (cs : List (List ℕ)) (d : Distance) (i j : ℕ) : ℕ × ℕ :=
  let rawCandidates := (cs.getD i []).flatMap fun x => (cs.getD j []).map (x, ·)
  let candidates := sorted (fun a b =>
    decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) rawCandidates
  chooseMin (fun xy => endpointScore cs d i j xy.1 xy.2) (0,0) candidates

def reduced (d : Distance) (x y z u v : ℕ) : Distance := fun a b =>
  if a = b then 0
  else if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then (d x y+d x z+d y z)/3
  else if a = u then (2*d x b+d y b)/3
  else if b = u then (2*d x a+d y a)/3
  else if a = v then (d y b+2*d z b)/3
  else if b = v then (d y a+2*d z a)/3
  else d a b

def d1 : Distance := reduced d0 1 0 2 6 7
def d2 : Distance := reduced d1 6 7 4 8 9
def d3 : Distance := reduced d2 5 3 9 10 11

def c0 : List (List ℕ) := [[0],[1],[2],[3],[4],[5]]
def c1 : List (List ℕ) := [[0,1],[2],[3],[4],[5]]
def c2 : List (List ℕ) := [[0,1],[2,4],[3],[5]]
def c3 : List (List ℕ) := [[3],[5],[8,9]]
def c4 : List (List ℕ) := [[3,5],[8,9]]

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => if a < b then true
      else if a = b then lexLE as bs else false

def mergeClusters (cs : List (List ℕ)) (i j x y : ℕ) : List (List ℕ) :=
  let a := cs.getD i []
  let b := cs.getD j []
  let aa := if a.getLast? = some x then a else a.reverse
  let bb := if b.head? = some y then b else b.reverse
  let rest := ((List.range cs.length).filter fun k => decide (k ≠ i ∧ k ≠ j)).map
    fun k => cs.getD k []
  (rest++[aa++bb]) |> sorted lexLE

def reduceClusters (cs : List (List ℕ)) (i u v : ℕ) : List (List ℕ) :=
  let c := cs.getD i []
  let rest := ((List.range cs.length).filter (· != i)).map fun k => cs.getD k []
  (rest++[[u,v]++c.drop 3]) |> sorted lexLE

def maxLabel (cs : List (List ℕ)) : ℕ := cs.flatten.foldl max 0

def expand (u v x y z : ℕ) : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a = u ∧ b = v then [x,y,z]++rest
    else if a = v ∧ b = u then [z,y,x]++rest
    else a :: expand u v x y z (b::rest)

def outputOrder : List ℕ :=
  expand 6 7 1 0 2 (expand 8 9 6 7 4 (expand 10 11 5 3 9 [10,11,8]))

/-- The output rotated/reversed into canonical form. -/
def order : Fin 6 → ℕ := ![0,1,5,3,4,2]
def boundaryPairs : List (ℕ × ℕ) := pairs (List.range 6)
def boundary (j : Fin 15) : ℕ × ℕ := boundaryPairs.getD j.val (0,1)
def interval (j : Fin 15) : Finset ℕ :=
  ((List.range 6).filter fun k => decide ((boundary j).1 < k ∧ k ≤ (boundary j).2)).toFinset.image
    fun k => order ⟨k%6,Nat.mod_lt _ (by decide)⟩
def observedPair (i : Fin 15) : ℕ × ℕ := boundary i
def design (i j : Fin 15) : ℚ :=
  if ((observedPair i).1 ∈ interval j) ↔ ((observedPair i).2 ∈ interval j) then 0 else 1
def designMatrix : Fin 15 → Fin 15 → ℚ :=
  ![![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1],
    ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0],
    ![0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1],
    ![1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0],
    ![1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1],
    ![0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0]]

def datum (i : Fin 15) : ℚ := d0 (observedPair i).1 (observedPair i).2
def linear (x : Fin 15 → ℚ) (i : Fin 15) : ℚ := ∑ j, design i j*x j
def objective (x : Fin 15 → ℚ) : ℚ := ∑ i, (linear x i-datum i)^2

def weights : Fin 15 → ℚ := ![4, 0, 0, 0, 4, 11/2, 9/4, 0, 21/4, 11/2, 0, 2, 13/2, 1/4, 13/2]

def gradient : Fin 15 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]

def inverse : Fin 15 → Fin 15 → ℚ :=
  ![![1/2, 0, 0, 0, -1/2, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1/2, 0, 1/2, 0, 1/2, 0, -1/2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1/2, -1/2, 0, 0, -1/2, 1/2, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1/2, 0, 1/2, 0, 1/2, 0, -1/2, 0, 0, 0, 0, 0, 0, 0],
    ![1/2, 1/2, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1/2, 0, 1/2, 0, 0, 0, 0, 1/2, 0],
    ![0, 0, 0, 0, 0, 0, 1/2, -1/2, 0, 0, 0, 0, 0, -1/2, 1/2],
    ![0, 0, 0, 0, 0, -1/2, 0, 1/2, 0, 0, 0, 1/2, 0, 0, -1/2],
    ![-1/2, 0, 0, 0, 1/2, 1/2, 0, 0, 0, 0, 0, -1/2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, -1/2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, -1/2, -1/2, 0, 1/2],
    ![0, 0, 1/2, 0, -1/2, 0, 0, 0, 0, -1/2, 0, 1/2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 1/2, 0, 1/2, 0, 0],
    ![0, 0, -1/2, 1/2, 0, 0, 0, 0, 0, 1/2, -1/2, 0, 0, 0, 0],
    ![0, 1/2, 0, -1/2, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0]]

def recover (d : Fin 15 → ℚ) (j : Fin 15) : ℚ := ∑ i, inverse j i*d i

noncomputable def realWeights : Fin 15 → ℝ := fun j => weights j
noncomputable def realLinear (x : Fin 15 → ℝ) (i : Fin 15) : ℝ := ∑ j, (design i j : ℝ)*x j
noncomputable def realObjective (x : Fin 15 → ℝ) : ℝ := ∑ i, (realLinear x i-(datum i : ℝ))^2
noncomputable def realRecover (d : Fin 15 → ℝ) (j : Fin 15) : ℝ := ∑ i, (inverse j i : ℝ)*d i

def compatible (a b : Finset ℕ) : Prop :=
  a ∩ b = ∅ ∨ a \ b = ∅ ∨ b \ a = ∅ ∨ (Finset.range 6) \ (a ∪ b) = ∅

instance compatibleDecidable (a b : Finset ℕ) : Decidable (compatible a b) := by
  unfold compatible
  infer_instance

def supported : Finset (Fin 15) := Finset.univ.filter fun j => 0 < weights j
def bridgeIndices : Finset (Fin 15) := supported.filter fun j =>
  1 < (interval j).card ∧ (interval j).card < 5 ∧
  ∀ k ∈ supported, compatible (interval j) (interval k)

def twoByTwo (j q : Fin 15) : Prop :=
  ((List.finRange 4).filter fun i => decide (quartet q i ∈ interval j)).length = 2

instance twoByTwoDecidable (j q : Fin 15) : Decidable (twoByTwo j q) := by
  unfold twoByTwo
  infer_instance

/-- An elementary input-consistency diagnostic for this finite instance. -/
def guardedBridges : Finset (Fin 15) := bridgeIndices.filter fun j =>
  ∀ q : Fin 15, twoByTwo j q → q.val < 6

def kalmanson (o : List ℕ) : Bool := (List.finRange 15).all fun q =>
  let x := fun i : Fin 4 => o.getD (quartet q i) 0
  let cross := d0 (x 0) (x 2)+d0 (x 1) (x 3)
  decide (d0 (x 0) (x 1)+d0 (x 2) (x 3) ≤ cross ∧
    d0 (x 0) (x 3)+d0 (x 1) (x 2) ≤ cross)

end FalseBridge

-- END SHARED DEFINITIONS

namespace FalseBridgeChallenge

open FalseBridge
open scoped BigOperators

/-- Theorem 1: literal binary degrees. -/
theorem binary_degrees : ∀ v : Fin 17,
    if v.val = 10 then indegree v.val = 0 ∧ outdegree v.val = 2
    else if v.val < 6 then indegree v.val = 1 ∧ outdegree v.val = 0
    else if v.val = 11 ∨ v.val = 13 ∨ v.val = 15 then
      indegree v.val = 2 ∧ outdegree v.val = 1
    else indegree v.val = 1 ∧ outdegree v.val = 2 := by
  sorry

/-- Theorem 1: strictly decreasing chronological ages. -/
theorem clock_positive : ∀ i : Fin 19,
    age (arcs.getD i.val (0,0)).2 < age (arcs.getD i.val (0,0)).1 := by
  sorry

/-- Theorem 1: positive finite edge parameters. -/
theorem positive_parameters : ∀ i : Fin 19,
    0 < survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 < 1 ∧
    (1/4 : ℚ) ≤ survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ≤ 7/8 := by
  sorry

/-- Theorem 1: normalized positive parent choices. -/
theorem inheritance_normalized : ∀ v : Fin 17, v.val ≠ 10 →
    ((parentChoices v.val).map Prod.snd).sum = 1 ∧
    (parentChoices v.val).all (fun pw => decide (0 < pw.2)) = true := by
  sorry

/-- Theorem 1: connected literal graph. -/
theorem graph_connected : ∀ v : Fin 17, v.val ∈ flood 17 arcs [10] := by
  sorry

/-- Theorem 1: sole internal network bridge. -/
theorem bridge_certificate : internalBridgeSides = [[2,3,4,5]] := by
  sorry

/-- Theorem 1: connected bridgeless level-3 core. -/
theorem core_certificate :
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).length = 12 ∧
    (List.range 10).all (fun k => (flood 17
      (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)) [7]).contains (k+7)) = true ∧
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).all
      (fun e => !isBridge e) = true := by
  sorry

/-- Theorem 1: literal parent-switching ancestor paths. -/
theorem switching_paths : ∀ s : Fin 8, ∀ v : Fin 17,
    (ancestors 17 s v.val).getLast? = some 10 ∧
    (List.zip (ancestors 17 s v.val) ((ancestors 17 s v.val).drop 1)).all
      (fun e => decide ((e.2,e.1) ∈ arcs)) = true := by
  sorry

/-- Theorem 1: exact displayed quartet supports. -/
theorem displayed_table : ∀ q : Fin 15, displayed q = expectedDisplayed q := by
  sorry

/-- Theorem 1: unique quartet in every switching. -/
theorem switching_four_point : ∀ s : Fin 8, ∀ q : Fin 15, ∀ j : Fin 3,
    j ≠ displayedIndex s q → treeSums s q (displayedIndex s q) < treeSums s q j := by
  sorry

/-- Theorem 1: exact first-merger finite-kernel evaluation. -/
theorem coalescent_table : ∀ q : Fin 15, ∀ j : Fin 3, cf q j = cfTable q j := by
  sorry

/-- Theorem 1: strictly positive normalized quartet laws. -/
theorem cf_probability : ∀ q : Fin 15,
    (∑ j, cfTable q j) = 1 ∧ ∀ j, 0 < cfTable q j := by
  sorry

/-- Theorem 1: six tree-like quartet rows. -/
theorem cut_rows : ∀ q : Fin 15, q.val < 6 →
    cfTable q 1 = cfTable q 2 ∧ 1/3 < cfTable q 0 := by
  sorry

/-- Proposition 3: tree-row majority margins. -/
theorem cut_majority_gap : ∀ q : Fin 15, q.val < 6 →
    (1/64 : ℚ) < cfTable q 0-cfTable q 1 := by
  sorry

/-- Theorem 1 and Proposition 3: strict blob minimum margins. -/
theorem blob_minimum_gap : ∀ q : Fin 15, 6 ≤ q.val →
    ∀ j : Fin 3, j ≠ minimumIndex q →
      (1/64 : ℚ) < cfTable q j-cfTable q (minimumIndex q) := by
  sorry

/-- Theorem 1: no displayed-quartet anomalies. -/
theorem no_quartet_anomalies : ∀ q : Fin 15, ∀ i j : Fin 3,
    i ∉ expectedDisplayed q → j ∈ expectedDisplayed q →
      cfTable q i < cfTable q j := by
  sorry

/-- Theorem 2: categorical population NANUQ distance. -/
theorem population_distance : ∀ a b : Fin 6, nqDistance a b = distanceTable a b := by
  sorry

/-- Proposition 3: explicit coordinate stability for blob rows. -/
theorem minimum_stable (q : Fin 15) (hq : 6 ≤ q.val) (p : Fin 3 → ℝ)
    (hp : ∀ j, |p j-(cfTable q j : ℝ)| < 1/128) :
    ∀ j, j ≠ minimumIndex q → p (minimumIndex q) < p j := by
  sorry

/-- Proposition 3: stability of all categorical decisions. -/
theorem decisions_stable (p : Fin 15 → Fin 3 → ℝ)
    (hp : ∀ q j, |p q j-(cfTable q j : ℝ)| < 1/128)
    (he : ∀ q : Fin 15, q.val < 6 → p q 1 = p q 2) :
    (∀ q : Fin 15, q.val < 6 → p q 1 = p q 2 ∧ p q 1 < p q 0) ∧
    (∀ q : Fin 15, 6 ≤ q.val → ∀ j, j ≠ minimumIndex q →
      p q (minimumIndex q) < p q j) := by
  sorry

/-- Theorem 2: complete deterministic selection trace. -/
theorem selection_trace :
    chosenClusters c0 d0 = (0,1) ∧ chosenEndpoints c0 d0 0 1 = (0,1) ∧
    chosenClusters c1 d0 = (1,3) ∧ chosenEndpoints c1 d0 1 3 = (2,4) ∧
    chosenClusters c2 d0 = (0,1) ∧ chosenEndpoints c2 d0 0 1 = (0,2) ∧
    chosenClusters c3 d2 = (0,1) ∧ chosenEndpoints c3 d2 0 1 = (3,5) ∧
    chosenClusters c4 d2 = (0,1) ∧ chosenEndpoints c4 d2 0 1 = (3,9) := by
  sorry

/-- Theorem 2: literal cluster transitions and fresh labels. -/
theorem cluster_transition_trace :
    mergeClusters c0 0 1 0 1 = c1 ∧
    mergeClusters c1 1 3 2 4 = c2 ∧
    mergeClusters c2 0 1 0 2 = [[1,0,2,4],[3],[5]] ∧
    reduceClusters [[1,0,2,4],[3],[5]] 0 6 7 = [[3],[5],[6,7,4]] ∧
    reduceClusters [[3],[5],[6,7,4]] 2 8 9 = c3 ∧
    mergeClusters c3 0 1 3 5 = c4 ∧
    mergeClusters c4 0 1 3 9 = [[5,3,9,8]] ∧
    reduceClusters [[5,3,9,8]] 0 10 11 = [[10,11,8]] ∧
    maxLabel [[1,0,2,4],[3],[5]] = 5 ∧
    maxLabel [[3],[5],[6,7,4]] = 7 ∧
    maxLabel [[5,3,9,8]] = 9 := by
  sorry

/-- Theorem 2: reverse reduction expansion. -/
theorem expansion_trace :
    expand 10 11 5 3 9 [10,11,8] = [5,3,9,8] ∧
    expand 8 9 6 7 4 [5,3,9,8] = [5,3,4,7,6] ∧
    outputOrder = [5,3,4,2,0,1] := by
  sorry

/-- Theorem 2: canonical circular output order. -/
theorem canonical_order :
    ((outputOrder.drop 4) ++ (outputOrder.take 4)) =
      (List.finRange 6).map order := by
  sorry

/-- Theorem 2: circular split matrix from literal intervals. -/
theorem design_entries : ∀ i j : Fin 15, design i j = designMatrix i j := by
  sorry

/-- Theorem 2: exact rational NNLS KKT certificate. -/
theorem projection_certificate :
    (∀ j, 0 ≤ weights j) ∧
    (∀ j, (∑ i, design i j*(linear weights i-datum i)) = gradient j) ∧
    (∀ j, 0 ≤ gradient j) ∧
    (∑ j, weights j*gradient j) = 0 ∧ objective weights = 9 := by
  sorry

/-- Theorem 2: real residual value. -/
theorem projection_value_real : realObjective realWeights = 9 := by
  sorry

/-- Theorem 2: exact real left inverse. -/
theorem inverse_roundtrip (x : Fin 15 → ℝ) : realRecover (realLinear x) = x := by
  sorry

/-- Theorem 2: real sum-of-squares identity. -/
theorem objective_gap (x : Fin 15 → ℝ) :
    realObjective x-9 = (∑ i, (realLinear (fun j => x j-realWeights j) i)^2)+6*x 10 := by
  sorry

/-- Theorem 2: global real NNLS optimality. -/
theorem projection_optimal (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    realObjective realWeights ≤ realObjective x := by
  sorry

/-- Theorem 2: uniqueness over all real nonnegative weights. -/
theorem projection_unique (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j)
    (heq : realObjective x = realObjective realWeights) : x = realWeights := by
  sorry

/-- Theorem 2: complete compatible positive internal support. -/
theorem projection_bridges :
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧ interval 8 = {2,3,4,5} ∧
    weights 13 = 1/4 := by
  sorry

/-- Section 5: conflict with quartet acde and finite guard. -/
theorem input_conflict : twoByTwo 13 6 ∧ guardedBridges = {8} := by
  sorry

/-- Theorem 2: all circular orders violate Kalmanson conditions. -/
theorem noncircular_certificate :
    ((List.range 6).permutations).all (fun o => !kalmanson o) = true := by
  sorry

/-- Theorem 2: false fitted bridge absent from literal network. -/
theorem finite_failure :
    internalBridgeSides = [[2,3,4,5]] ∧
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧
    interval 8 = {2,3,4,5} ∧ weights 13 = 1/4 := by
  sorry

end FalseBridgeChallenge
