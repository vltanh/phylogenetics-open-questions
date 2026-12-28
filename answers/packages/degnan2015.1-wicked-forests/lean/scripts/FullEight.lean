module

public import Std

set_option autoImplicit false

@[expose] public section

namespace FullEight.Data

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

def leafCount (s : Nat) : Nat :=
  ((List.range (s.log2+1)).filter s.testBit).length

def pairs (k : Nat) := k*(k-1)/2

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k

def copies (a b : Nat) : Nat :=
  ((List.range (a-b)).map fun i => pairs (a-i)).prod

/-- With smaller children first, the sizes identify the shape. -/
def Tree.profile (t : Tree) : List Nat := t.nodes.map leafCount

def shapes : Nat → Nat → Nat → List Tree
  | 0, _, _ => []
  | fuel+1, n, first =>
    if n == 1 then [.tip first] else
    ((List.range (n/2)).map Nat.succ).flatMap fun k =>
      (shapes fuel k first).flatMap fun l =>
        ((shapes fuel (n-k) (first+k)).filter fun r =>
          k != n-k || decide (l.profile ≤ r.profile)).map (.fork l ·)

def permuteMask : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, m =>
    if m = 0 then 0 else
      let r := permuteMask xs (m >>> 1)
      if m &&& 1 = 0 then r else x ||| r

def profiles (root : Bool) : Tree → List (Nat × List Nat)
  | .tip _ => [(1, [])]
  | .fork l r =>
    (profiles false l).flatMap fun (a,p) =>
      (profiles false r).flatMap fun (b,q) =>
        let s := l.mask ||| r.mask
        let counts := if root then [1] else (List.range (a+b)).map Nat.succ
        counts.map fun u => (u, p ++ q ++ List.replicate (a+b-u) s)

def shapeList (n : Nat) (keep : Nat → Bool) : List Tree :=
  (shapes n n 0).filter fun t => t.nodes.all keep

def lowest (x : Nat) : Nat := x ^^^ (x &&& (x-1))

/-- Singleton images at a specified insertion rank. -/
def image : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, p =>
    let j := p / fact k
    let prev := image k (p % fact k)
    prev.take j ++ [1 <<< k] ++ prev.drop j

/-- An entry associates a source shape with weighted rival positions.
Position g encodes shape g/8! and permutation g%8!, starting at zero. -/
def mixtures : List (Nat × List (Nat × Nat)) := [
  (15,[(18,645103),(2,622063),(5,672479),(11,805959)]),
  (15,[(32,645103),(5,610543),(22,805959),(5,875231)]),
  (15,[(3,631007),(8,645103),(2,622063),(3,863983)]),
  (15,[(48,645103),(5,632303),(36,805959),(7,873351)]),
  (15,[(2,631007),(20,645103),(5,610543),(13,805959)]),
  (15,[(564,645103),(64,644815),(2,622063),(130,644543),(44,610559),(285,777591),(39,777167)]),
  (15,[(635,644815),(2,644543),(27,610559),(498,610543),(225,789111),(825,805959)]),
  (15,[(10,622063),(9,644527),(4,610559),(12,805959),(6,777591)]),
  (15,[(264,644831),(2364,645103),(80,621503),(495,610543),(376,789111),(1149,805959)]),
  (15,[(1047,645103),(35,644815),(73,622063),(260,644543),(124,610559),(78,806247),(477,777591)]),
  (15,[(8424,645103),(1296,622063),(1944,644543),(648,609983),(3952,868311),(585,863423)]),
  (15,[(125,645103),(5,622063),(40,644543),(12,806247),(68,873351)]),
  (15,[(254,622079),(2184,645103),(240,644815),(470,644543),(20,609983),(141,806247),(1059,863983)]),
  (15,[(10,644831),(34,645103),(6,622063),(5,671471),(13,805959)]),
  (15,[(55,645103),(15,644543),(10,610543),(5,671471),(2,806247),(23,868311)]),
  (15,[(13,645103),(2,622063),(3,644543),(1,609983),(6,868311),(1,867887)]),
  (15,[(8424,645103),(1296,622063),(1944,644543),(648,609983),(3952,873351),(585,867887)]),
  (15,[(16,645103),(5,632303),(4,610543),(7,868311)]),
  (15,[(16,645103),(5,632303),(4,610543),(7,873351)]),
  (15,[(8424,645103),(1296,622063),(1944,644543),(648,609983),(3952,873351),(585,872927)]),
  (15,[(1270,645103),(220,622063),(310,644543),(100,609983),(93,872927),(627,863983)]),
  (15,[(8424,645103),(1296,622063),(1944,644543),(648,609983),(3952,863983),(585,863423)]),
  (15,[(42,644831),(106,644815),(84,622063),(34,644543),(33,875519),(51,886735),(132,863983)]),
  (15,[(1260,622079),(3013,645103),(157,644815),(305,622063),(26,667847),(274,887039),(52,863711),(1213,886735)]),
  (15,[(30,644831),(390,645103),(100,644815),(10,621503),(50,875519),(35,875231),(172,863983),(43,863423)]),
  (15,[(628,622079),(1429,645103),(61,644815),(145,622063),(26,667847),(178,887039),(569,886735)]),
  (15,[(338,645103),(46,644815),(20,622063),(90,644543),(44,671471),(44,875519),(5,875231),(133,863983)]),
  (15,[(109,622079),(253,645103),(32,622063),(5,685391),(34,887039),(107,886735)]),
  (15,[(20,645103),(5,644527),(2,610247),(13,777591)]),
  (15,[(30,622079),(70,645103),(10,644815),(15,777591),(14,886959),(1,863567)]),
  (15,[(125,645103),(5,644815),(40,610559),(12,789111),(68,886959)]),
  (15,[(12,622079),(30,645103),(4,644815),(1,622063),(2,667847),(11,886959)]),
  (15,[(12,622079),(30,645103),(4,644815),(1,622063),(12,886959),(1,863567)]),
  (15,[(110,645103),(20,644815),(30,610559),(34,777591),(15,886839),(11,863423)]),
  (15,[(110,645103),(20,644527),(30,610559),(4,789111),(51,886839),(5,863423)]),
  (19,[(10,645086),(5,645026),(1,863636),(8,863549)]),
  (19,[(4,644789),(1,645026),(2,805706),(3,863549)])]

end FullEight.Data

open FullEight.Data
namespace FullEight

/- The replay enumerates compatible pair sequences directly. A code
identifies an unordered tree regardless of the order in which its clades
were made. Row addresses are always relative to the source orientation. -/

abbrev Lookup := Std.HashMap Nat Nat

structure Vertex where
  code : Nat
  shape : Nat
  back : ByteArray
  deriving Inhabited

structure Catalogue where
  vertices : Array Vertex
  shapeList : Array Tree
  center : Array Nat
  index : Lookup

def arrangements : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun a => (arrangements k (xs.erase a)).map (a :: ·)

def renameMap (xs : List Nat) : ByteArray := Id.run do
  let mut tab := ByteArray.emptyWithCapacity 256
  for m in [:256] do
    tab := tab.push (permuteMask xs m).toUInt8
  return tab

def maps (p : List Nat) : ByteArray × ByteArray :=
  let rows := p.map fun x => 1 <<< x
  let cols := (List.range 8).map fun i => 1 <<< (p.idxOf i)
  (renameMap rows,renameMap cols)

/-- The proper clades of an eight-leaf topology occupy descending nine-bit slots. -/
@[inline] def put (x m : Nat) : Nat :=
  let one := 35253226045953
  let high := one <<< 8
  let lt := ((((x ||| high) - one*m) &&& high) ^^^ high) >>> 8
  let first := lt ^^^ (lt &&& (lt-1))
  let move := x &&& (lt * 511)
  (x ^^^ move) ||| (move <<< 9) ||| (first*m)

def treeCode (t : Tree) : Nat :=
  (t.nodes.filter (· != 255)).foldl put 0

def relabel (p : ByteArray) (x : Nat) : Nat := Id.run do
  let mut z := 0
  for j in [:6] do
    z := put z (p[(x >>> (j*9)) &&& 255]!).toNat
  return z

def catalogue : Catalogue := Id.run do
  let perms := (arrangements 8 (List.range 8)).map maps
  let shapes := (Data.shapeList 8 (fun _ => true)).toArray
  let mut centers := #[]
  let mut vs := #[]
  let mut lookup : Lookup := .emptyWithCapacity 135135
  for h in [:shapes.size] do
    let identity := treeCode shapes[h]!
    for (p,q) in perms do
      let key := relabel p identity
      if !(lookup.contains key) then
        lookup := lookup.insert key vs.size
        vs := vs.push ⟨key,h,q⟩
    centers := centers.push (lookup.get! identity)
  return ⟨vs,shapes,centers,lookup⟩

def blank (n : Nat) : ByteArray := Id.run do
  let mut xs := ByteArray.emptyWithCapacity n
  for _ in [:n] do xs := xs.push 0
  return xs

/-- At each event choose two extant lineages lying in the population,
insert their merger and fill the vacated slot with the last lineage.
The final merger at the root is forced. -/
def fill (lookup : Lookup) (width offset : Nat) (pops : Array Nat)
    (remaining lines code : Nat) (values : ByteArray) : ByteArray := Id.run do
  match remaining with
  | 0 =>
    let idx := (lookup.get! code) * width + offset
    let count := values[idx]!
    if count ≥ 80 then panic! "counter overflow"
    return values.set! idx (count+1)
  | steps+1 =>
    let k := 5-steps
    let s := pops[k]!
    let n := 8-k
    let high := 8 * (n-1)
    let last := lines >>> high
    let lower := lines &&& ((1 <<< high)-1)
    let mut v := values
    for i in [:n] do
      let a := (lines >>> (8*i)) &&& 255
      if a &&& s == a then
        for j in [i+1:n] do
          let b := (lines >>> (8*j)) &&& 255
          if b &&& s == b then
            let q := lower ||| (b <<< (8*i))
            let r := if j+1 == n then q else q ^^^ ((last ^^^ b) <<< (8*j))
            v := fill lookup width offset pops steps r (put code (a|||b)) v
    return v

def counts (c : Catalogue) (h : Nat) : ByteArray := Id.run do
  let states := profiles true c.shapeList[h]!
  let mut v := blank (c.vertices.size*states.length)
  for ((_,y),k) in states.zipIdx do
    v := fill c.index states.length k y.toArray 6 0x8040201008040201 0 v
  return v


def oriented (c : Catalogue) (i j : Nat) : Nat :=
  c.index.get! (relabel c.vertices[i]!.back c.vertices[j]!.code)

def position (c : Catalogue) (id : Nat) : Nat :=
  let map := renameMap (image 8 (id%40320))
  let key := treeCode c.shapeList[id/40320]!
  c.index.get! (relabel map key)

structure Table where
  size : Nat
  own : ByteArray
  values : ByteArray
  rank : Nat
  positive : Array (Array Nat)
  bits : Array Nat
  forbidden : Array Nat
  deriving Inhabited

def column (xs : ByteArray) (n j : Nat) := xs.extract (j*n) ((j+1)*n)

/-- Give the same bit to identical columns. Each mixture is tested
against the integer history table before its bit mask is used. -/
def exclusions (c : Catalogue) (h n : Nat) (values own : ByteArray) :
    IO (Array Nat × Array Nat) := do
  let mut dict : Std.HashMap ByteArray Nat := {}
  let mut required := #[]
  for (s,row) in mixtures do
    if s != h then continue
    let weights := row.map fun (w,j) => (w,column values n (position c j))
    let total := (weights.map Prod.fst).sum
    if total == 0 then throw (IO.userError "empty mixture")
    for i in [:n] do
      let lhs := (weights.map fun (w,x) => w*(x[i]!).toNat).sum
      if lhs > total*(own[i]!).toNat then throw (IO.userError "invalid mixture")
    let mut code := 0
    for (_,key) in weights do
      if !dict.contains key then dict := dict.insert key (1 <<< dict.size)
      code := code ||| (dict.get! key)
    required := required.push code
  if required.isEmpty then return (#[],#[])
  let bits := c.vertices.mapIdx fun j _ => dict.getD (column values n j) 0
  return (bits,required)

def tabulate (c : Catalogue) (h : Nat) : IO Table := do
  let states := profiles true c.shapeList[h]!
  let root := states.findIdx (fun (_,p) => p.all (· == 255))
  let n := states.length
  let values := counts c h
  let own := column values n c.center[h]!
  let (bits,forbidden) ← exclusions c h n values own
  let mut positive := Array.emptyWithCapacity c.vertices.size
  let mut total := 0
  for j in [:c.vertices.size] do
    let mut row := #[]
    total := total + (values[j*n+root]!).toNat
    for i in [:n] do
      if values[j*n+i]! > own[i]! then row := row.push i
    positive := positive.push row
  if total != copies 8 1 then throw (IO.userError "all-root count")
  return ⟨n,own,values,(own[root]!).toNat,positive,bits,forbidden⟩

/-- For gains P,Q the two extremal ratios are positive bounds on
multipliers in an inequality P + rQ ≤ 0. -/
def compatible (t : Table) (a b : Nat) : Bool := Id.run do
  let mut m := 0
  let mut u := 1
  let mut n := 0
  let mut v := 1
  let aa := t.size*a
  let bb := t.size*b
  for i in t.positive[a]! do
    let own := (t.own[i]!).toNat
    let x := (t.values[aa+i]!).toNat - own
    let y := own - (t.values[bb+i]!).toNat
    if y == 0 then return true
    if m*y < x*u then
      m := x
      u := y
  for i in t.positive[b]! do
    let own := (t.own[i]!).toNat
    let x := (t.values[bb+i]!).toNat - own
    let y := own - (t.values[aa+i]!).toNat
    if y == 0 then return true
    if n*y < x*v then
      n := x
      v := y
  return m*n > u*v

structure Region where
  base : Table
  width : Nat
  localRows : Array Table
  forward : Array Nat
  backward : Array Nat
  adj : Array Nat
  data : Array Nat
  edges : Nat

/-- Center a possible family at a member maximizing rank count,
breaking ties by shape index. Every surviving edge satisfies the
pair obstruction for each source among the center and the endpoints. -/
def localRegion (c : Catalogue) (ts : Array Table) (h : Nat) : Region := Id.run do
  let t := ts[h]!
  let mut ids := #[]
  let mut rows := #[]
  let mut rev := #[]
  for i in [:c.vertices.size] do
    let u := c.vertices[i]!.shape
    let a := ts[u]!
    if a.rank > t.rank || (a.rank == t.rank && u > h) || t.positive[i]!.isEmpty then
      continue
    let r := oriented c i c.center[h]!
    if a.positive[r]!.isEmpty then continue
    ids := ids.push i
    rows := rows.push a
    rev := rev.push r
  let n := ids.size
  let mut raw := Array.replicate (n*n) 0
  let mut degree := Array.replicate n 0
  let mut edges := 0
  for i in [:n] do
    let a := rows[i]!
    for j in [:i] do
      if !compatible t ids[i]! ids[j]! then continue
      let b := rows[j]!
      let u := oriented c ids[i]! ids[j]!
      if a.positive[u]!.isEmpty || !compatible a rev[i]! u then continue
      let v := oriented c ids[j]! ids[i]!
      if b.positive[v]!.isEmpty || !compatible b rev[j]! v then continue
      edges := edges+1
      raw := raw.set! (i*n+j) (u+1)
      raw := raw.set! (j*n+i) (v+1)
      degree := degree.set! i (degree[i]!+1)
      degree := degree.set! j (degree[j]!+1)
  let order := (Array.range n).qsort fun i j =>
    degree[i]! > degree[j]! || (degree[i]! == degree[j]! && i < j)
  let mut adjacency := #[]
  let mut orientedRows := Array.emptyWithCapacity (n*n)
  for i in order do
    let mut mask := 0
    for j in [:n] do
      let p := raw[i*n+order[j]!]!
      if p != 0 then mask := mask ||| (1 <<< j)
      orientedRows := orientedRows.push (p-1)
    adjacency := adjacency.push mask
  return ⟨t,n,order.map (rows[·]!),order.map (ids[·]!),order.map (rev[·]!),adjacency,
          orientedRows,edges⟩

def covered (g : Region) (chosen : List Nat) : Bool := Id.run do
  if !g.base.forbidden.isEmpty then
    let mask := chosen.foldl (fun m j => m ||| g.base.bits[g.forward[j]!]!) 0
    if g.base.forbidden.any (fun s => mask &&& s == s) then return true
  for i in chosen do
    let t := g.localRows[i]!
    if !t.forbidden.isEmpty then
      let mut mask := t.bits[g.backward[i]!]!
      for j in chosen do
        if i != j then mask := mask ||| t.bits[g.data[i*g.width+j]!]!
      if t.forbidden.any (fun s => mask &&& s == s) then return true
  return false

@[inline] def localPair (g : Region) (i j k : Nat) : Bool :=
  let offset := i*g.width
  compatible g.localRows[i]! g.data[offset+j]! g.data[offset+k]!

def prune (g : Region) (chosen : List Nat) (v q : Nat) : Nat := Id.run do
  if chosen.isEmpty then return q
  let mut keep := q
  let mut left := q
  for _ in [:g.width] do
    if left == 0 then break
    let bit := lowest left
    let w := bit.log2
    left := left ^^^ bit
    for i in chosen do
      if !(localPair g v i w && localPair g i v w && localPair g w i v) then
        keep := keep ^^^ bit
        break
  return keep

def color (g : Region) (p : Nat) : List (Nat × Nat) := Id.run do
  let mut order := []
  let mut rest := p
  let mut available := 0
  let mut current := 0
  for _ in [:g.width] do
    if rest == 0 then break
    if available == 0 then
      available := rest
      current := current + 1
    let bit := lowest available
    let i := bit.log2
    order := (i,current) :: order
    rest := rest ^^^ bit
    available := available ^^^ bit
    available := available ^^^ (available &&& g.adj[i]!)
  return order

def containsAtLeast (p k : Nat) : Bool := Id.run do
  let mut x := p
  for _ in [:k] do
    if x == 0 then return false
    x := x &&& (x-1)
  return true

/-- The first count records families reaching the weighted test.
The second counts families left without an exclusion. -/
def inspectRegion (g : Region) (chosen : List Nat) (p : Nat) : Nat → Nat × Nat
  | 0 => (1,if covered g chosen then 0 else 1)
  | k+1 => Id.run do
    let mut left := p
    let mut total := 0
    let mut missed := 0
    for (i,bound) in color g p do
      if bound ≤ k then break
      left := left ^^^ (1 <<< i)
      let next := left &&& g.adj[i]!
      if containsAtLeast next k then
        let q := prune g chosen i next
        let (a,b) := inspectRegion g (i :: chosen) q k
        total := total+a
        missed := missed+b
    return (total,missed)

end FullEight

open FullEight
def main : IO Unit := do
  let c := catalogue
  if c.vertices.size != 135135 then throw (IO.userError "incomplete catalogue")
  let mut tables := #[]
  for h in [:c.shapeList.size] do
    let t ← tabulate c h
    tables := tables.push t
  IO.println "shape ranks candidates edges excluded"
  for h in [:tables.size] do
    let g := localRegion c tables h
    let (tested,missed) := inspectRegion g [] ((1 <<< g.width)-1) 15
    if missed != 0 then throw (IO.userError s!"uncovered family at shape {h}")
    IO.println s!"{h} {g.base.rank} {g.width} {g.edges} {tested}"
