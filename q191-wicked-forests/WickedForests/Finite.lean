import Std
import Std.Internal.Rat

/-! Finite multispecies-coalescent certificates. One lineage per species,
rooted unranked gene topologies, up to eight distinctly labelled leaves.
There are no external data files or package dependencies. -/

namespace WickedForests

open Std
abbrev Q := Std.Internal.Rat

/-- A species tree shape. Leaves are singleton bit masks on the taxon set. -/
inductive Tree
  | tip (label : Nat)
  | fork (left right : Tree)
  deriving Inhabited, Repr

def Tree.mask : Tree → Nat
  | .tip i => 1 <<< i
  | .fork l r => l.mask ||| r.mask

def Tree.nodes : Tree → List Nat
  | .tip _ => []
  | .fork l r => l.nodes ++ r.nodes ++ [l.mask ||| r.mask]

def encode (nodes : List Nat) : Nat :=
  nodes.foldl (fun t s => t ||| (1 <<< s)) 0

/-- Unordered binary shapes with their leaves consecutively numbered.
Equal-size subtrees may produce duplicates; the orbit builder removes them. -/
def shapeTrees : Nat → Nat → Nat → List Tree
  | 0, _, _ => []
  | fuel+1, n, first =>
    if n == 1 then [.tip first] else Id.run do
      let mut result := []
      for k in [1:n/2+1] do
        for l in shapeTrees fuel k first do
          for r in shapeTrees fuel (n-k) (first+k) do
            result := .fork l r :: result
      return result

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | h::t => (x::h::t) :: (insertEverywhere x t).map (h :: ·)

def permutations : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (permutations n).flatMap (insertEverywhere n)

/-- Relabel all lineage masks using the union with their lowest set bit. -/
def labelTable (p : Array Nat) : Array Nat := Id.run do
  let mut table := #[0]
  for mask in [1:(1 <<< p.size)] do
    let rest := mask &&& (mask-1)
    let leaf := (mask ^^^ rest).log2
    table := table.push (table[rest]! ||| (1 <<< p[leaf]!))
  return table

def renamed (clades : List Nat) (table : Array Nat) : Nat :=
  clades.foldl (fun t s => t ||| (1 <<< table[s]!)) 0

structure Vertex where
  clades : List Nat
  shape : Nat
  toRep : Array Nat
  fromRep : Array Nat
  deriving Inhabited

structure Universe where
  reps : Array Tree := #[]
  vertices : Array Vertex := #[]
  index : HashMap Nat Nat := {}
  deriving Inhabited

def leafCount (s : Nat) : Nat :=
  ((List.range (s.log2+1)).filter s.testBit).length

def makeUniverse (n : Nat) (keep : Nat → Bool) : Universe := Id.run do
  let maps := (permutations n).map fun p =>
    let forward := labelTable p.toArray
    let backward := (Array.range (1 <<< n)).foldl
      (fun a s => a.set! forward[s]! s) (Array.replicate (1 <<< n) 0)
    (forward, backward)
  let mut u : Universe := {}
  for t in shapeTrees n n 0 do
    if t.nodes.all keep && !u.index.contains (encode t.nodes) then
      let s := u.reps.size
      u := { u with reps := u.reps.push t }
      for (forward, backward) in maps do
        let code := renamed t.nodes forward
        unless u.index.contains code do
          let v := ⟨t.nodes.map (forward[·]!), s, backward, forward⟩
          u := { u with index := u.index.insert code u.vertices.size, vertices := u.vertices.push v }
  return u

/-- Choose two different extant lineages once, with their next merged clade. -/
def merges : List Nat → List (Nat × List Nat)
  | [] => []
  | h::tail =>
    (tail.zipIdx.map fun (j, i) => (h ||| j, (h ||| j)::tail.eraseIdx i)) ++
    ((merges tail).map fun (m, rest) => (m, h::rest))

structure History where
  lines : List Nat
  gene : Nat
  counts : Nat
  deriving Inhabited

/-- Enumerate the possible ordered Kingman pair choices in one population.
At the root only completed genealogies are kept. Place three bits per
population in the event-count vector (n ≤ 8). The clade filter may restrict gene topologies. -/
def extend (keep : Nat → Bool) (root : Bool) (s : Nat) : Nat → Nat → History → List History
  | 0, _, _ => []
  | fuel+1, k, state =>
    let rest := (merges state.lines).flatMap fun (m, lines) =>
      if keep m then extend keep root s fuel (k+1) { state with lines, gene := state.gene ||| (1 <<< m) }
      else []
    if !root || state.lines.length == 1 then
      { state with counts := state.counts ||| (k <<< (3*s)) } :: rest
    else rest

def histories (keep : Nat → Bool) (root : Bool) : Tree → List History
  | .tip i => [⟨[1 <<< i], 0, 0⟩]
  | .fork l r =>
    let left := histories keep false l
    let right := histories keep false r
    let s := l.mask ||| r.mask
    left.flatMap fun a => right.flatMap fun b =>
      let lines := a.lines ++ b.lines
      extend keep root s lines.length 0 ⟨lines, a.gene ||| b.gene, a.counts ||| b.counts⟩

abbrev Counts := HashMap Nat Nat
abbrev Rows := HashMap Nat Counts

def tally (t : Tree) (keep : Nat → Bool := fun _ => true) : Rows := Id.run do
  let mut table : Rows := {}
  for h in histories keep true t do
    table := table.alter h.counts fun old =>
      some ((old.getD {}).alter h.gene fun count => some (count.getD 0 + 1))
  return table

def canWin (u : Universe) (t : Tree) (rows : Rows) : Nat := Id.run do
  let mut mask := 0
  let own := encode t.nodes
  for (_, row) in rows.toList do
    let matched := row.getD own 0
    for (gene, count) in row.toList do
      if count > matched then mask := mask ||| (1 <<< (u.index.get! gene))
  return mask

/-- Neighbours of each labelled topology, computed using representatives
of the relabelling action. The graph is a necessary condition. -/
def graph (u : Universe) (wins : Array Nat) : Array Nat := Id.run do
  let mut base := #[]
  for (t, si) in u.reps.toList.zipIdx do
    let mut neighbors := #[]
    for j in [:u.vertices.size] do
      if (wins[si]!).testBit j then
        let v := u.vertices[j]!
        let opposite := u.index.get! (renamed t.nodes v.toRep)
        if (wins[v.shape]!).testBit opposite then neighbors := neighbors.push j
    base := base.push neighbors
  return u.vertices.map fun v =>
    (base[v.shape]!).foldl (fun mask j =>
      mask ||| (1 <<< (u.index.get! (renamed u.vertices[j]!.clades v.fromRep)))) 0

/-- A componentwise two-rival obstruction in one row of the proposed family. -/
def blocked (u : Universe) (tables : Array Rows) (family : List Nat) : Bool :=
  family.any fun i =>
    let v := u.vertices[i]!
    let own := encode (u.reps[v.shape]!).nodes
    let codes := ((family.erase i).map fun j => renamed u.vertices[j]!.clades v.toRep)
    codes.zipIdx.any fun (a, k) =>
      (codes.drop (k+1)).any fun b =>
        (tables[v.shape]!).toList.all fun (_, row) =>
          row.getD a 0 + row.getD b 0 ≤ 2 * row.getD own 0

/-- Independent colour classes. For each prefix the last colour is a valid
upper bound on its clique number. Entries are returned in reverse order. -/
def colorOrder (adj : Array Nat) (candidates : Nat) : List (Nat × Nat) := Id.run do
  let mut remaining := candidates
  let mut order := []
  let mut color := 0
  -- Each iteration colours at least one vertex. 'while' would express the
  -- same algorithm, but the explicit bound keeps the definition total.
  for _ in [:adj.size] do
    if remaining == 0 then break
    color := color + 1
    let mut available := remaining
    for _ in [:adj.size] do
      if available == 0 then break
      let bit := available ^^^ (available &&& (available-1))
      let i := bit.log2
      order := (i, color) :: order
      remaining := remaining ^^^ bit
      available := (available ^^^ bit) ^^^ ((available ^^^ bit) &&& adj[i]!)
  return order

/-- Number of candidate cliques and number having no exclusion witness. -/
def auditCliques (adj : Array Nat) (exclude : List Nat → Bool)
    (chosen : List Nat) (candidates : Nat) : Nat → Nat × Nat
  | 0 => (1, if exclude chosen then 0 else 1)
  | k+1 => Id.run do
    let mut p := candidates
    let mut found := 0
    let mut missed := 0
    for (i, color) in colorOrder adj candidates do
      if color < k+1 then break
      let (f, m) := auditCliques adj exclude (i::chosen) (p &&& adj[i]!) k
      found := found + f
      missed := missed + m
      p := p ^^^ (1 <<< i)
    return (found, missed)

def upperCertificate (n forbidden : Nat) (keep : Nat → Bool := fun _ => true) : Nat × Nat × Nat × Nat := Id.run do
  let u := makeUniverse n keep
  let tables := u.reps.map (fun t => tally t keep)
  let wins := u.reps.mapIdx fun i t => canWin u t tables[i]!
  let adj := graph u wins
  let mut found := 0
  let mut missed := 0
  for t in u.reps do
    let i := u.index.get! (encode t.nodes)
    let (f, m) := auditCliques adj (blocked u tables) [i] adj[i]! (forbidden-1)
    found := found + f
    missed := missed + m
  return (u.vertices.size, u.reps.size, found, missed)

theorem six_upper_check : upperCertificate 6 4 = (945, 6, 0, 0) := by native_decide

theorem seven_upper_check : upperCertificate 7 8 = (10395, 11, 1072, 0) := by native_decide

/-- Every leaf is in a cherry exactly when every internal clade has even size.
The eight-taxon class ranges over all 105 perfect matchings of the labels. -/
theorem eight_four_cherry_upper_check :
    upperCertificate 8 13 (fun m => leafCount m % 2 == 0) = (1575, 2, 182, 0) := by
  native_decide

end WickedForests

namespace WickedForests

open Std
open Std.Internal (mkRat)

abbrev EdgeList := List (Nat × Nat)

def sevenFamily : List EdgeList := [
  [(12,50),(18,50),(30,1),(62,1),(65,1)],
  [(12,1),(13,1),(77,55),(18,270),(50,1)],
  [(18,1),(19,1),(83,55),(12,270),(44,1)],
  [(12,1),(44,1),(65,32),(109,1),(18,990)],
  [(65,76),(97,6),(12,248),(109,20),(18,990)],
  [(18,1),(50,1),(65,32),(115,1),(12,990)],
  [(65,76),(97,6),(18,248),(115,20),(12,990)]]

/-- The three possible root positions adjacent to three prescribed cherries. -/
def sixFamily : List EdgeList := [
  [(3,50),(12,50),(15,1),(48,270)],
  [(3,50),(48,50),(51,1),(12,270)],
  [(12,50),(48,50),(60,1),(3,270)]]

def eightFamily : List EdgeList := [
  [(12,10),(76,10),(48,150),(124,10),(3,20),(131,50)],
  [(48,4100),(192,1400),(240,100),(12,5900),(252,100),(3,9900)],
  [(12,4000),(192,1400),(204,100),(48,5900),(252,100),(3,9900)],
  [(12,300),(48,300),(60,100),(192,500),(252,800),(3,9900)],
  [(48,4100),(192,1400),(240,100),(3,5900),(243,100),(12,9900)],
  [(3,4100),(192,1400),(195,100),(48,5900),(243,100),(12,9900)],
  [(3,300),(48,300),(51,100),(192,500),(243,800),(12,9900)],
  [(12,4000),(192,1400),(204,100),(3,5900),(207,100),(48,9900)],
  [(3,4100),(192,1400),(195,100),(12,5900),(207,100),(48,9900)],
  [(3,200),(12,200),(15,100),(192,500),(207,800),(48,9900)],
  [(48,10),(176,10),(12,150),(188,10),(3,20),(67,50)],
  [(12,1),(76,1),(3,312),(79,1),(48,1),(176,59)],
  [(3,1),(67,1),(12,312),(79,1),(48,1),(176,59)],
  [(48,1),(176,1),(3,312),(179,1),(12,1),(76,59)],
  [(3,1),(131,1),(48,312),(179,1),(12,1),(76,59)]]

def parse (nodes : List Nat) (s : Nat) : Nat → Tree
  | 0 => .tip s.log2
  | fuel+1 =>
    if leafCount s ≤ 1 then .tip s.log2 else
      let candidates := nodes.filter fun a => a != s && a &&& s == a
      let first := candidates.foldl (fun best a =>
        if leafCount a > leafCount best then a else best)
        (s ^^^ (s &&& (s-1)))
      .fork (parse nodes first fuel) (parse nodes (s ^^^ first) fuel)

def pairs (k : Nat) := k*(k-1)/2

def power (x : Q) : Nat → Q
  | 0 => 1
  | n+1 => power x n * x

/-- P(a to b along this particular ordered list of merges), in x = exp(-t).
The distinct pure-death rates give this finite partial fraction expansion. -/
def sequenceWeight (a b : Nat) (x : Q) : Q :=
  let rates := ((List.range (a-b+1)).map (fun i => pairs (b+i)))
  rates.foldl (fun value r =>
    let denominator := (rates.erase r).foldl (fun (z : Int) (s : Nat) => z*(Int.ofNat s-Int.ofNat r)) 1
    value + power x r / (denominator : Q)) 0

def historyWeight (t : Tree) (edges : EdgeList) (y scale : Nat) : Q :=
  let nodes := t.nodes
  let count := fun s => (y >>> (3*s)) &&& 7
  nodes.foldl (fun w s =>
    let below := (nodes.filter fun a => a != s && a &&& s == a).map count
    let a := leafCount s - below.sum
    if s == t.mask then
      let d := (List.range (a-1)).foldl (fun z i => z * pairs (i+2)) 1
      w / ((d : Int) : Q)
    else
      let h := (edges.lookup s).getD scale
      w * sequenceWeight a (a-count s) (mkRat ((scale : Int) - (h : Int)) scale)) 1

def familyCheck (n : Nat) (family : List EdgeList) (margin : Q)
    (scale : Nat := 1000) (restrict : Bool := false) : Bool := Id.run do
  let full := (1 <<< n)-1
  let genes := family.map fun edges => encode (full :: edges.map Prod.fst)
  if genes.eraseDups.length != family.length then return false
  let allowed := genes.foldl (· ||| ·) 0
  for (edges, i) in family.zipIdx do
    let t := parse (edges.map Prod.fst) full n
    if encode t.nodes != genes[i]! || t.mask != full then return false
    unless edges.all (fun (_, h) => h > 0 && h < scale) do return false
    let mut masses := Array.replicate family.length (0 : Q)
    let mut total : Q := 0
    for (y, row) in (tally t (fun m => !restrict || allowed.testBit m)).toList do
      let w := historyWeight t edges y scale
      unless w > 0 do return false
      total := total + w * (((row.toList.map Prod.snd).sum : Int) : Q)
      masses := masses.mapIdx fun j old => old + w * (((row.getD genes[j]! 0) : Int) : Q)
    if restrict then
      unless total > 0 && total ≤ 1 do return false
    else unless total == 1 do return false
    for j in [:family.length] do
      if i != j && !(masses[i]! + margin < masses[j]!) then return false
  return true

theorem six_lower_check : familyCheck 6 sixFamily 0 = true := by native_decide
theorem eight_lower_check : familyCheck 8 eightFamily (mkRat 6 1000000000) 10000 true = true := by
  native_decide

theorem seven_lower_check : familyCheck 7 sevenFamily (mkRat 3 100000) = true := by native_decide

end WickedForests
