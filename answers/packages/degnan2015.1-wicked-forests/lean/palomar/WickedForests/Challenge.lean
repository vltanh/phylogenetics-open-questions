module

public import Std
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

/-!
# Wicked forests and anomalous gene trees

Leaves have singleton masks. Each postorder population profile fixes
a block of consecutive events per population. Legal linear extensions
count the sequences in a row. Finite bit tables test these counts in
parallel. Weighted rival obstructions are checked against every row.

For arbitrary input sizes, the survival variables enter through rational
polynomials. The explicit integer grid tests simultaneous strict signs.
The forest maximum takes the largest passing sublist of the topology list.
The comb operators and aligned histories address the asymptotic bounds.
-/

@[expose] public section
namespace WickedForests
section
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
abbrev Q := Rat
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
abbrev EdgeList := List (Nat × Nat)
def sevenFamily : List EdgeList := [
  [(12,50),(18,50),(30,1),(62,1),(65,1)],
  [(12,1),(13,1),(77,55),(18,270),(50,1)],
  [(18,1),(19,1),(83,55),(12,270),(44,1)],
  [(12,1),(44,1),(65,32),(109,1),(18,990)],
  [(65,76),(97,6),(12,248),(109,20),(18,990)],
  [(18,1),(50,1),(65,32),(115,1),(12,990)],
  [(65,76),(97,6),(18,248),(115,20),(12,990)]]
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
def pairedFamily : List EdgeList :=
  let pairs := [3,12,48,192]
  pairs.flatMap fun a => pairs.flatMap fun b => pairs.flatMap fun c =>
    pairs.flatMap fun d =>
      if a < b && [a,b,c,d].eraseDups.length == 4 then
        [[(a,500),(b,1000),(a+b,1),(c,3000),(a+b+c,1),(d,6000)]]
      else []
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
def shuffles : List Nat → List Nat → List (List Nat)
  | [], ys => [ys]
  | x :: xs, ys =>
    let tails := shuffles xs
    let rec prepend : List Nat → List (List Nat)
      | [] => [x :: xs]
      | y :: zs => ((tails (y :: zs)).map (x :: ·)) ++ ((prepend zs).map (y :: ·))
    prepend ys
def ranks : Tree → List (List Nat)
  | .tip _ => [[]]
  | .fork l r =>
    let s := l.mask ||| r.mask
    (ranks l).flatMap fun a => (ranks r).flatMap fun b => (shuffles a b).map (· ++ [s])
structure Record where
  exit : Nat
  events : List Nat
  weight : Nat
  mass : Nat
  deriving Inhabited
def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k
def copies (a b : Nat) : Nat :=
  ((List.range (a-b)).map fun i => pairs (a-i)).prod
def transition (N scale h a b : Nat) : Nat :=
  let rates := (List.range (a-b+1)).map fun i => pairs (b+i)
  let term (r : Nat) :=
    let den := ((rates.erase r).map fun u => (u-r)+(r-u)).prod
    fact N / den * (scale-h)^r * scale^(N-r)
  ((rates.zipIdx.map fun (r,i) => if i%2 == 0 then term r else 0).sum) -
    ((rates.zipIdx.map fun (r,i) => if i%2 == 1 then term r else 0).sum)
def histories (N scale : Nat) (edges : EdgeList) (root : Bool) : Tree → List Record
  | .tip _ => [⟨1, [], 1, 1⟩]
  | .fork l r =>
    let s := l.mask ||| r.mask
    let h := (edges.lookup s).getD scale
    (histories N scale edges false l).flatMap fun u =>
      (histories N scale edges false r).flatMap fun v =>
        let a := u.exit + v.exit
        let exits := if root then [1] else (List.range a).map Nat.succ
        exits.map fun b =>
          let w := if root then fact N / copies a 1 else transition N scale h a b
          ⟨b, u.events ++ v.events ++ List.replicate (a-b) s, u.weight * v.weight * w,
            u.mass * v.mass * w * copies a b⟩
def repunit (width count : Nat) : Nat :=
  ((1 <<< (width*count))-1) / ((1 <<< width)-1)
def columns (width : Nat) : List (List Nat) → List Nat
  | [] => []
  | x :: xs =>
    let ys := columns width xs
    if xs.isEmpty then x else List.zipWith (fun a b => a ||| (b <<< width)) x ys
def panel (width stride : Nat) : List Tree → List Nat
  | [] => []
  | t :: ts =>
    let xs := columns width (ranks t)
    let ys := panel width stride ts
    if ts.isEmpty then xs else List.zipWith (fun a b => a ||| (b <<< stride)) xs ys
def rankMask (width stride : Nat) : List Tree → Nat
  | [] => 0
  | t :: ts => repunit width (ranks t).length ||| (rankMask width stride ts <<< stride)
def permitted (n ones row pop : Nat) : Nat :=
  let bad := row &&& (ones * ((1 <<< n)-1-pop))
  ((ones <<< n) - bad) >>> n &&& ones
def countRow (n valid : Nat) (cols : List Nat) (pops : List Nat) : Nat :=
  (List.zipWith (permitted n valid) cols pops).foldl (· &&& ·) valid
def compareRow (n scale stride valid selector sumMask offset : Nat) (cols : List Nat)
    (trees : List Tree) (margin : Q) (den : Nat) (source : Tree) (edges : EdgeList)
    (index : Nat) (restrict : Bool) : Bool :=
  let records := histories (pairs n) scale edges true source
  let masses := (records.map fun y =>
    (((countRow n valid cols y.events * sumMask) >>> offset) &&& selector) * y.weight).sum
  let read (i : Nat) := (masses >>> (i*stride)) &&& ((1 <<< stride)-1)
  let own := read index
  let selected := ((List.range trees.length).map read).sum
  (!restrict || (0 < selected && selected ≤ den)) &&
    records.all (fun r => 0 < r.weight) && (records.map Record.mass).sum == den &&
    (List.range trees.length).all fun j =>
      j == index || decide ((own:Int) * margin.den + margin.num * den < (read j:Int) * margin.den)
def familyCheck (n : Nat) (family : List EdgeList) (margin : Q)
    (scale : Nat := 1000) (restrict : Bool := false) : Bool :=
  let full := (1 <<< n)-1
  let trees := family.map fun row => parse (row.map Prod.fst) full n
  let genes := family.map fun row => encode (full :: row.map Prod.fst)
  let N := pairs n
  let den := (fact N)^(n-1) * scale^(N*(n-2))
  let width := n+1
  let lanes := if n ≤ 7 then 32 else 128
  let stride := width * lanes * (if n ≤ 7 then 8 else 4)
  let valid := rankMask width stride trees
  let cols := panel width stride trees
  let sumMask := repunit width lanes
  let offset := width * (lanes-1)
  let selector := repunit stride trees.length * ((1 <<< width)-1)
  6 ≤ n && n ≤ 8 && 0 < scale && lanes < 1 <<< width &&
    den < 1 <<< stride && genes.eraseDups.length == family.length &&
    (trees.zip family).zipIdx.all fun ((t,row),i) =>
      t.mask == full && encode t.nodes == genes[i]! &&
      row.length == n-2 && row.all (fun (_,h) => 0 < h && h < scale) &&
      (ranks t).length ≤ lanes &&
      compareRow n scale stride valid selector sumMask offset cols trees margin den t row i restrict
def Tree.profile (t : Tree) : List Nat := t.nodes.map leafCount
def shapes : Nat → Nat → Nat → List Tree
  | 0, _, _ => []
  | fuel+1, n, first =>
    if n == 1 then [.tip first] else
    ((List.range (n/2)).map Nat.succ).flatMap fun k =>
      (shapes fuel k first).flatMap fun l =>
        ((shapes fuel (n-k) (first+k)).filter fun r =>
          k != n-k || decide (l.profile ≤ r.profile)).map (.fork l ·)
def concatenate (stride : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| (concatenate stride xs <<< stride)
def strata (width : Nat) : Nat → List Nat × List Nat
  | 0 => ([], [])
  | k+1 =>
    let (f,b) := strata width k
    let slots := List.range (k+1)
    let one := repunit width (fact k)
    let stride := width * fact k
    let forward := slots.map fun i =>
      concatenate stride (slots.map fun j =>
        if i = j then one <<< k else f[if i < j then i else i-1]!)
    let backward := slots.map fun i =>
      concatenate stride (slots.map fun j =>
        if i = k then one <<< j else
          let x := b[i]!
          let below := x &&& (one*((1 <<< j)-1))
          below ||| ((x ^^^ below) <<< 1))
    (forward,backward)
def permuteMask : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, m =>
    if m = 0 then 0 else
      let r := permuteMask xs (m >>> 1)
      if m &&& 1 = 0 then r else x ||| r
def canonical (n one : Nat) (f : List Nat) : Tree → Nat
  | .tip _ => one
  | .fork l r =>
    let both := canonical n one f l &&& canonical n one f r
    if l.profile = r.profile then
      let a := permuteMask f l.mask
      let b := permuteMask f r.mask
      both &&& ((((one <<< n) + b) - a) >>> n)
    else both
def denseBits (width size x : Nat) : Nat :=
  ((List.range (size.log2+1)).foldl (fun a i =>
    let g := 1 <<< i
    let mesh := repunit (2*width*g) ((size+2*g-1)/(2*g))
    (a ||| (a >>> ((width-1)*g))) &&& (mesh * ((1 <<< (2*g))-1))) x)
def legalMask (n one : Nat) (f : List Nat) : List Nat → List Nat → Nat
  | x :: xs, y :: ys =>
    if y = (1 <<< n)-1 then one else
    permitted n one (permuteMask f x) y &&& legalMask n one f xs ys
  | _, _ => one
def legalRank : List Nat → List Nat → Bool
  | x :: xs, y :: ys => (x &&& y == x) && legalRank xs ys
  | _, _ => true
def profiles (root : Bool) : Tree → List (Nat × List Nat)
  | .tip _ => [(1, [])]
  | .fork l r =>
    (profiles false l).flatMap fun (a,p) =>
      (profiles false r).flatMap fun (b,q) =>
        let s := l.mask ||| r.mask
        let counts := if root then [1] else (List.range (a+b)).map Nat.succ
        counts.map fun u => (u, p ++ q ++ List.replicate (a+b-u) s)
def matching (t : Tree) : List (Nat × List Nat) :=
  let orders := ranks t
  (profiles true t).map fun (_,y) => ((orders.filter (legalRank · y)).length,y)
def forward (n one : Nat) (f : List Nat) (t g : Tree) : Nat :=
  let rs := ranks g
  if (ranks t).length < rs.length then one else
  (matching t).foldl (fun mask (h,y) =>
    if rs.length ≤ h then mask else
    let count := (rs.map (fun r => legalMask n one f r y)).sum
    mask ||| (((((one <<< n) + count) - one*(h+1)) >>> n) &&& one)) 0
def joint (n : Nat) (t g : Tree) : Nat :=
  let (f,b) := strata (n+1) n
  let one := repunit (n+1) (fact n)
  denseBits (n+1) (fact n) (forward n one f t g &&& forward n one b g t)
def orientations (n : Nat) (g : Tree) : Nat :=
  denseBits (n+1) (fact n) (canonical n (repunit (n+1) (fact n)) (strata (n+1) n).1 g)
def shapeList (n : Nat) (keep : Nat → Bool) : List Tree :=
  (shapes n n 0).filter fun t => t.nodes.all keep
def upperRows (n : Nat) (ts : List Tree) (t : Tree) : Nat :=
  concatenate (fact n) (ts.map fun g => joint n t g)
def uniqueMask (n : Nat) (ts : List Tree) : Nat :=
  concatenate (fact n) (ts.map fun g => orientations n g)
def bitCount (size x : Nat) : Nat :=
  ((List.range (size.log2+1)).foldl (fun a j =>
    let g := 1 <<< j
    let mask := repunit (2*g) ((size+2*g-1)/(2*g)) * ((1 <<< g)-1)
    (a &&& mask) + ((a >>> g) &&& mask)) x)
def swapPlan (size i : Nat) : List (Nat × Nat) :=
  let f := fact (i-1)
  let spread := repunit (fact (i+1)) (size / fact (i+1))
  (List.range i).map fun d =>
    let bits := ((1 <<< f)-1) * repunit ((i+1)*f) (i-d)
    ((1+(d+1)*(i-1))*f,(bits <<< (d*f))*spread)
def swapLabels (size i x : Nat) : Nat :=
  ((swapPlan size i).map fun z =>
    ((x &&& z.2) <<< z.1) ||| ((x >>> z.1) &&& z.2)).sum
def act (size : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, p, x =>
    if p+1 = fact (k+1) then x else
    let j := p / fact k
    let u := (List.range (k-j)).foldl (fun v i => swapLabels size (j+i+1) v) x
    act size k (p % fact k) u
structure Graph where
  n : Nat
  size : Nat
  rows : List Nat
  deriving Inhabited
def Graph.adj (g : Graph) (i : Nat) : Nat :=
  let f := fact g.n
  act g.size g.n (i % f) g.rows[i/f]!
def bitIndex (x : Nat) : Nat :=
  let r := (x % ((1 <<< 512)-1)).log2
  let s := (x % ((1 <<< 511)-1)).log2
  r + 512 * ((s + 1022 - r) % 511)
def lowest (x : Nat) : Nat := x ^^^ (x &&& (x-1))
def bitPositions : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => bitIndex (lowest x) :: bitPositions k (x &&& (x-1))
def compressPlan (size : Nat) (ps : List Nat) : List (Nat × Nat) :=
  let indices := ps.zipIdx
  (List.range (size.log2+1)).map fun j =>
    let s := 1 <<< j
    (s,(indices.map fun z =>
        if (z.1-z.2) &&& s = 0 then 0 else 1 <<< (z.1 - (z.1-z.2)%s)).sum)
def compress (plan : List (Nat × Nat)) (x : Nat) : Nat :=
  plan.foldl (fun a z =>
    let move := a &&& z.2
    (a ^^^ move) ||| (move >>> z.1)) x
structure LocalGraph where
  size : Nat
  data : Nat
  deriving Inhabited
def localize (g : Graph) (x : Nat) : LocalGraph :=
  let size := bitCount g.size x
  let ps := bitPositions size x
  let plan := compressPlan g.size ps
  ⟨size,concatenate size (ps.map fun i => compress plan (x &&& g.adj i))⟩
def LocalGraph.adj (g : LocalGraph) (i : Nat) : Nat :=
  (g.data >>> (g.size*i)) &&& ((1 <<< g.size)-1)
def LocalGraph.index (g : LocalGraph) (x : Nat) : Nat :=
  if g.size ≤ 992 then
    let r := (x % ((1 <<< 32)-1)).log2
    let s := (x % ((1 <<< 31)-1)).log2
    r + 32 * ((s + 62 - r) % 31)
  else bitIndex x
def colorSteps (g : LocalGraph) : Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, _, order => order
  | k+1, rest, openSet, color, order =>
    let c := if openSet = 0 then color+1 else color
    let a := if openSet = 0 then rest else openSet
    let x := lowest a
    let i := g.index x
    let next := a ^^^ x
    colorSteps g k (rest ^^^ x) (next ^^^ (next &&& g.adj i)) c ((x,c) :: order)
def colorOrder (g : LocalGraph) (candidates : Nat) : List (Nat × Nat) :=
  colorSteps g (bitCount g.size candidates) candidates 0 0 []
def search (g : LocalGraph) (chosen : Nat) (candidates : Nat) : Nat → List Nat
  | 0 => [chosen]
  | k+1 =>
    let step (out : Nat × List Nat) (q : Nat × Nat) :=
      if k < q.2 then
        let i := g.index q.1
        let p := out.1 ^^^ q.1
        (p, search g (q.1 ||| chosen) (p &&& g.adj i) k ++ out.2)
      else out
    ((colorOrder g candidates).foldl step (candidates,[])).2
def makeGraph (n : Nat) (ts : List Tree) : Graph :=
  ⟨n,ts.length * fact n,ts.map (upperRows n ts)⟩
def witnesses : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 7, 8, 7 => [(317,371,401), (317,363,401), (347,389,401), (347,386,401)]
  | 7, 8, 8 => [(349,129,303), (349,129,302), (115,123,268), (115,123,234), (124,116,181), (124,116,180), (349,110,303), (349,110,302), (124,81,181), (124,81,180), (116,124,269), (116,124,235), (129,305,349), (129,304,349), (111,108,271), (111,108,237), (112,109,270), (112,109,236), (125,84,167), (125,84,166), (126,93,131), (126,93,130), (324,116,349), (123,115,179), (123,115,178), (123,81,179), (123,81,178), (115,110,268), (115,110,234), (319,123,124)]
  | 7, 8, 9 => [(250,251,331), (250,161,331), (251,321,331), (251,320,331), (166,319,331), (166,316,331), (196,155,331), (250,321,331), (250,320,331), (199,169,304), (199,169,298), (208,178,295), (208,178,292)]
  | 7, 8, 10 => [(185,60,92), (185,93,105)]
  | 8, 12, 0 => [(67,17,68), (64,26,68), (59,27,68), (67,48,49), (64,17,48), (59,17,26)]
  | 8, 12, 1 => [(78,27,28), (78,29,42), (78,43,52), (78,53,54)]
  | 8, 13, 0 => [(67,12,68), (64,17,68), (59,26,27)]
  | 8, 13, 1 => [(78,4,27), (78,28,29), (78,42,43)]
  | _, _, _ => []
def image : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, p =>
    let j := p / fact k
    let prev := image k (p % fact k)
    prev.take j ++ [1 <<< k] ++ prev.drop j
def pullback (n i j : Nat) : List Nat :=
  let a := image n (i % fact n)
  (image n (j % fact n)).map fun x => 1 <<< (a.idxOf x)
def scoreRow (n one : Nat) (back : List Nat) : List Nat → List Nat → Nat
  | x :: xs, p :: ps =>
    let forbidden := one*((1 <<< n)-1) ^^^ p
    let bad := (one * permuteMask back x) &&& forbidden
    (((one <<< n) - bad) >>> n) &&& scoreRow n one back xs ps
  | _, _ => one
def scores (n one : Nat) (pops : List Nat) (ts : List Tree) (i j : Nat) : Nat :=
  let back := pullback n i j
  let g := ts[j / fact n]!
  ((ranks g).map fun r => scoreRow n one back r pops).sum
def obstruction (n : Nat) (ts : List Tree) (i j k : Nat) : Bool :=
  let t := ts[i / fact n]!
  let records := matching t
  let one := repunit (n+1) records.length
  let pops := columns (n+1) (records.map Prod.snd)
  let own := concatenate (n+1) (records.map Prod.fst)
  let high := one <<< n
  let a := scores n one pops ts i j
  let b := scores n one pops ts i k
  ((high + 2*own - (a+b)) &&& high) == high
def covers (n : Nat) (ts : List Tree) (ids : List Nat)
    (triple : Nat × Nat × Nat) : Nat :=
  let (i,j,k) := triple
  if i < ids.length && j < ids.length && k < ids.length &&
      i != j && i != k && j != k && obstruction n ts ids[i]! ids[j]! ids[k]! then
    (1 <<< i) ||| (1 <<< j) ||| (1 <<< k)
  else 0
def testsAt (ts : List Tree) (g : Graph) (mask shape forbidden : Nat) :
    List Nat × List Nat :=
  let x := mask &&& g.rows[shape]!
  let h := localize g x
  let ids := bitPositions h.size x ++ [(shape+1) * fact g.n-1]
  let hints := witnesses g.n forbidden shape
  let exclusions := hints.map (covers g.n ts ids)
  let found := search h (1 <<< h.size) ((1 <<< h.size)-1) (forbidden-1)
  (found,found.filter fun q => !(exclusions.any fun u => u != 0 && u &&& q == u))
def auditAt (ts : List Tree) (g : Graph) (mask shape forbidden : Nat) : Nat × Nat :=
  let result := testsAt ts g mask shape forbidden
  (result.1.length,result.2.length)
def summarize (total : Nat) (counts : List (Nat × Nat)) : Nat × Nat × Nat × Nat :=
  (total, counts.length, (counts.map Prod.fst).sum, (counts.map Prod.snd).sum)
def upperCertificate (n forbidden : Nat) (keep : Nat → Bool := fun _ => true) :
    Nat × Nat × Nat × Nat :=
  let ts := shapeList n keep
  let g := makeGraph n ts
  let mask := uniqueMask n ts
  summarize (bitCount g.size mask)
    ((List.range ts.length).map fun i => auditAt ts g mask i forbidden)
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
def testMixture (ts : List Tree) (m : Nat × List (Nat × Nat)) : Bool :=
  let t := ts[m.1]!
  let records := matching t
  let one := repunit 24 records.length
  let pops := columns 24 (records.map Prod.snd)
  let own := concatenate 24 (records.map Prod.fst)
  let i := (m.1+1) * fact 8 - 1
  let total := (m.2.map Prod.fst).sum
  let combined := (m.2.map fun z => z.1 * scores 8 one pops ts i z.2).sum
  let high := one <<< 23
  m.1 < ts.length && (ranks t).length ≤ 80 && 0 < total && total * 80 < 1 <<< 23 &&
    m.2.all (fun z => 0 < z.1 && z.2 / fact 8 < ts.length && (ranks ts[z.2 / fact 8]!).length ≤ 80) &&
    ((high + total * own - combined) &&& high) == high
def mixtureCheck : Bool :=
  mixtures.all (testMixture (shapeList 8 (fun _ => true)))
namespace Comb
def step (success failure : Nat) (tail : Nat → Nat) (a : Nat) : Nat :=
  success * tail (a+1) + failure * a * tail (a+2)
def score (tail : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [] => tail
  | (p,q)::rest => step p q (score tail rest)
def base (p q : Nat) (f : Nat → Nat) := p*f 1 + q*f 2
def eval (b : Nat) (tail : Nat → Nat) : List Nat → Nat → Nat
  | [] => tail
  | p::ps => step p (b-p) (eval b tail ps)
def evenScore (b : Nat) (f : Nat → Nat) (xs : List Nat) : Nat :=
  xs.casesOn (f 0) (fun p ps => base p (b-p) (eval b f ps))
def sameBottom : List Nat → List Nat → Prop
  | x::y::xs, a::b::ys => xs = ys ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  | xs, ys => xs = ys
end Comb
namespace Anchors
inductive Alignment where
  | tip (species rival : Nat)
  | fork (left right : Alignment)
deriving DecidableEq
open Alignment
def leaves (rival : Bool) : Alignment → List Nat
  | tip a b => [if rival then b else a]
  | fork l r => leaves rival l ++ leaves rival r
def nodes : Alignment → List Alignment
  | tip a b => [tip a b]
  | fork l r => fork l r :: (nodes l ++ nodes r)
def internal : Alignment → Bool
  | tip .. => false
  | fork .. => true
def cherry : Alignment → Bool
  | fork (tip ..) (tip ..) => true
  | _ => false
def Overlap (l r : List Nat) := ∃ a, a ∈ l ∧ a ∈ r
def Anchored (t : Alignment) :=
  ∀ c ∈ nodes t, cherry c = true → Overlap (leaves false c) (leaves true c)
def marked (side : Bool) : Alignment → Nat
  | fork (tip a b) (tip ..) => if side then b else a
  | _ => 0
def signature (side : Bool) (t : Alignment) : List Nat :=
  ((nodes t).filter cherry).map (marked side)
abbrev Schedule := List (Alignment × Alignment)
def WellPlaced (t : Alignment) (s : Schedule) :=
  ∀ z ∈ s, z.1 ∈ nodes t ∧ internal z.1 = true ∧ z.2 ∈ nodes t
def Legal (side : Bool) (s : Schedule) :=
  ∀ z ∈ s, leaves side z.1 ⊆ leaves false z.2
instance (side : Bool) (s : Schedule) : Decidable (Legal side s) := by
  unfold Legal
  infer_instance
end Anchors
end
noncomputable section
open Finset Filter
namespace Grid
variable {σ : Type}
inductive Form (σ : Type) where
  | const (a : ℤ)
  | var (i : σ)
  | add (p q : Form σ)
  | mul (p q : Form σ)
namespace Form
def value {R : Type} [CommRing R] (x : σ → R) : Form σ → R
  | .const a => a
  | .var i => x i
  | .add p q => value x p + value x q
  | .mul p q => value x p * value x q
def degree : Form σ → ℕ
  | .const _ => 0
  | .var _ => 1
  | .add p q => max p.degree q.degree
  | .mul p q => p.degree + q.degree
def weight : Form σ → ℕ
  | .const a => a.natAbs+1
  | .var _ => 1
  | .add p q => p.weight + q.weight
  | .mul p q => 2*p.weight*q.weight
def derivative [DecidableEq σ] (i : σ) : Form σ → Form σ
  | .const _ => .const 0
  | .var j => .const (if j = i then 1 else 0)
  | .add p q => .add (derivative i p) (derivative i q)
  | .mul p q => .add (.mul (derivative i p) q) (.mul p (derivative i q))
def product : List (Form σ) → Form σ
  | [] => .const 1
  | p :: ps => .mul p (product ps)
end Form
def Cube (x : σ → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Positive (ps : List (Form σ)) (x : σ → ℝ) := ∀ p ∈ ps, 0 < p.value x
def Feasible (ps : List (Form σ)) : Prop :=
  ∃ x : σ → ℝ, (∀ i, 0 < x i ∧ x i < 1) ∧ Positive ps x
def walls [Fintype σ] (ps : List (Form σ)) : List (Form σ) :=
  ps ++ Finset.univ.toList.flatMap fun i =>
    [Form.var i, Form.add (.const 1) (.mul (.const (-1)) (.var i))]
variable {I J : Type} [Fintype I] [Fintype J]
def matrixSum (A : I → J → ℤ) : ℕ := ∑ i, ∑ j, (A i j).natAbs
def height (A : I → J → ℤ) : ℕ := (2 * matrixSum A + 1) ^ Fintype.card J
section
variable [DecidableEq σ] [Fintype σ]
def radix (p : Form σ) : ℕ := (Fintype.card (Option σ) * p.degree + 1)^Fintype.card σ + 1
def extent (p : Form σ) : ℕ := Fintype.card (Option σ) * (radix p * p.degree)
abbrev Index (p : Form σ) := Option σ → Fin (radix p)
abbrev Nodes (p : Form σ) := σ → Fin (extent p + 1)
def jet (p : Form σ) : Option σ → Form σ
  | none => p
  | some i => p.derivative i
def samples (p : Form σ) (e : Index p) (g : Nodes p) : ℤ :=
  ∏ j, ((jet p j).value (fun i => ((g i).val:ℤ))) ^ (e j).val
def budget (p : Form σ) : ℕ := Fintype.card (Index p) * height (samples p)
end
variable [Fintype σ] [DecidableEq σ]
def Form.denominator (d : ℕ) : Form σ → ℕ
  | .const _ => 1
  | .var _ => d
  | .add p q | .mul p q => denominator d p * denominator d q
def Form.numerator (d : ℕ) (v : σ → Fin (d+1)) : Form σ → ℤ
  | .const a => a
  | .var i => (v i).val
  | .add p q => numerator d v p * q.denominator d + p.denominator d * numerator d v q
  | .mul p q => numerator d v p * numerator d v q
def mesh (ps : List (Form σ)) : ℕ :=
  let p := Form.product (walls ps)
  4 * budget p * p.weight
def Test (ps : List (Form σ)) : Prop :=
  ∃ v : σ → Fin (mesh ps+1), ∀ p ∈ walls ps, 0 < p.numerator (mesh ps) v
instance (ps : List (Form σ)) : Decidable (Test ps) := by
  unfold Test
  infer_instance
end Grid
open Grid
inductive Expr (σ : Type) where
  | const (q : ℚ)
  | var (i : σ)
  | add (p q : Expr σ)
  | mul (p q : Expr σ)
namespace Expr
variable {σ : Type}
def value (x : σ → ℝ) : Expr σ → ℝ
  | .const q => q
  | .var i => x i
  | .add p q => value x p + value x q
  | .mul p q => value x p * value x q
def denom : Expr σ → ℕ
  | .const q => q.den
  | .var _ => 1
  | .add p q | .mul p q => denom p * denom q
def clear : Expr σ → Form σ
  | .const q => .const q.num
  | .var i => .var i
  | .add p q =>
    .add (.mul (clear p) (.const q.denom)) (.mul (.const p.denom) (clear q))
  | .mul p q => .mul (clear p) (clear q)
def power (x : Expr σ) : ℕ → Expr σ
  | 0 => .const 1
  | n+1 => .mul x (power x n)
def total (ps : List (Expr σ)) : Expr σ := ps.foldr .add (.const 0)
end Expr
def finiteEdges (t : Tree) := (t.nodes.filter (· != t.mask)).toFinset
abbrev Edge (t : Tree) := ↥(finiteEdges t)
def finiteTerm {σ : Type} (x : Expr σ) (a b : ℕ) : Expr σ :=
  let rates := (List.range (a-b+1)).map fun j => pairs (b+j)
  Expr.total (rates.map fun r =>
    let diff := ((rates.erase r).map fun k : ℕ => (k:ℤ)-r).prod
    .mul (.const ((diff:ℚ)⁻¹)) (x.power r))
def survival (t : Tree) (s : ℕ) : Expr (Edge t) :=
  if h : s ∈ finiteEdges t then .var ⟨s,h⟩ else .const 1
abbrev Row (t : Tree) := (ℕ × List ℕ) × Expr (Edge t)
def factors (t : Tree) (root : Bool) : Tree → List (Row t)
  | .tip _ => [((1,[]),.const 1)]
  | .fork l r =>
    (factors t false l).flatMap fun ((a,p),u) =>
      (factors t false r).flatMap fun ((b,q),v) =>
        let s := l.mask ||| r.mask
        let exits := if root then [1] else (List.range (a+b)).map Nat.succ
        exits.map fun z =>
          let w := if root then Expr.const ((copies (a+b) 1:ℚ)⁻¹) else
            finiteTerm (survival t s) (a+b) z
          ((z,p ++ q ++ List.replicate (a+b-z) s),Expr.mul (.mul u v) w)
def countAt (g : Tree) (y : List ℕ) : ℕ := ((ranks g).filter (legalRank · y)).length
def law (t g : Tree) : Expr (Edge t) :=
  Expr.total ((factors t true t).map fun ((_,y),w) =>
    .mul (.const (countAt g y)) w)
def difference (t g : Tree) : Expr (Edge t) :=
  .add (law t g) (.mul (.const (-1)) (law t t))
def inequalities (t : Tree) (gs : List Tree) :=
  gs.map fun g => (difference t g).clear
def probability (t g : Tree) (length : Edge t → ℝ) :=
  (law t g).value (fun s => Real.exp (-length s))
def Beats (t : Tree) (gs : List Tree) :=
  ∃ length : Edge t → ℝ, (∀ s, 0 < length s) ∧
    ∀ g ∈ gs, probability t t length < probability t g length
def splits (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a => ((List.range m).filter fun b =>
    0 < a && a < b && a &&& b == 0 && a ||| b == m).map fun b => (a,b)
def universeFrom : ℕ → ℕ → List Tree
  | 0, _ => []
  | fuel+1, m =>
    if leafCount m = 1 then [.tip m.log2] else
    (splits m).flatMap fun (a,b) => (universeFrom fuel a).flatMap fun l =>
      (universeFrom fuel b).map (.fork l ·)
def universeOn (n : ℕ) := universeFrom (2^n) (2^n-1)
inductive Canonical : ℕ → Tree → Prop
  | tip {m} (u : leafCount m = 1) : Canonical m (.tip m.log2)
  | fork {a b m l r} (h : leafCount m ≠ 1)
      (lt : a < b) (sm : b < m) (pos : 0 < a)
      (disjoint : a &&& b = 0) (union : a ||| b = m)
      (hl : Canonical a l) (hr : Canonical b r) : Canonical m (.fork l r)
def others (t : Tree) (f : List Tree) := f.filter (fun g => encode g.nodes != encode t.nodes)
def Wicked (f : List Tree) :=
  2 ≤ f.length ∧ (f.map fun t => encode t.nodes).Nodup ∧ ∀ t ∈ f, Beats t (others t f)
def Accept (f : List Tree) :=
  2 ≤ f.length ∧ (f.map fun t => encode t.nodes).Nodup ∧
    ∀ t ∈ f, Test (inequalities t (others t f))
instance (f : List Tree) : Decidable (Accept f) := by
  unfold Accept
  infer_instance
def response (f : List Tree) := if Accept f then f.length else 0
def maximum (basis : List Tree) :=
  (basis.sublists.map response).toFinset.sup id
def sequenceMass (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ s, (∏ u ∈ s.erase r, ((u:ℝ)-r))⁻¹ * Real.exp (r * (-x))
def rates (a b : ℕ) := (List.range (a-b+1)).map fun i => pairs (b+i)
def rowCount (t : Tree) (gs : List Tree) : ℕ :=
  let ps := inequalities t gs
  ((Finset.univ : Finset (Edge t → Fin (mesh ps + 1))).filter fun v =>
    ∀ p ∈ walls ps, 0 < p.numerator (mesh ps) v).card
def certified (f : List Tree) : Prop :=
  2 ≤ f.length ∧ (f.map fun t => encode t.nodes).Nodup ∧
    ∀ t ∈ f, 0 < rowCount t (others t f)
instance (f : List Tree) : Decidable (certified f) := by
  unfold certified
  infer_instance
def tailCount (basis : List Tree) (q : ℕ) :=
  (basis.sublists.filter fun f => decide (q ≤ f.length ∧ certified f)).length
def total (basis : List Tree) :=
  ((List.range basis.length).map fun q => min 1 (tailCount basis (q+1))).sum
end

open Finset Filter Real Grid
open scoped Topology
namespace Grid
variable {σ : Type} [Fintype σ] [DecidableEq σ]
theorem finite_criterion (ps : List (Form σ)) : Feasible ps ↔ Test ps := by sorry
end Grid
theorem joint_criterion (t : Tree) (gs : List Tree) :
    Beats t gs ↔ Test (inequalities t gs) := by sorry
theorem anomalous_criterion (t g : Tree) :
    (∃ length : Edge t → ℝ, (∀ s, 0 < length s) ∧
      probability t t length < probability t g length) ↔ Test (inequalities t [g]) := by sorry
theorem universe_exact (n : ℕ) (t : Tree) :
    t ∈ universeOn n ↔ Canonical (2^n-1) t := by sorry
theorem forest_criterion (f : List Tree) : Wicked f ↔ Accept f := by sorry
theorem exact_maximum (n : ℕ) :
    (∀ f, f.Sublist (universeOn n) → Wicked f → f.length ≤ maximum (universeOn n)) ∧
    (maximum (universeOn n) = 0 ∨ ∃ f, f.Sublist (universeOn n) ∧ Wicked f ∧
      f.length = maximum (universeOn n)) := by sorry
theorem row_count (t : Tree) (gs : List Tree) :
    0 < rowCount t gs ↔ Beats t gs := by sorry
theorem tail_count (basis : List Tree) (q : ℕ) :
    0 < tailCount basis (q+1) ↔ q < maximum basis := by sorry
theorem explicit_sum (n : ℕ) :
    total (universeOn n) = maximum (universeOn n) := by sorry
theorem sequence_initial (s : Finset ℕ) (hs : s.Nonempty) :
    sequenceMass s 0 = if s.card = 1 then 1 else 0 := by sorry
theorem sequence_deriv (s : Finset ℕ) {a : ℕ} (ha : a ∈ s) (x : ℝ) :
    HasDerivAt (sequenceMass s) (sequenceMass (s.erase a) x - a*sequenceMass s x) x := by sorry
theorem sequence_positive (s : Finset ℕ) (hs : s.Nonempty) (x : ℝ) (hx : 0 < x) :
    0 < sequenceMass s x := by sorry
theorem finite_edge_value {σ : Type} (z : Expr σ) (p : σ → ℝ)
    {x : ℝ} (survive : z.value p = Real.exp (-x)) (a b : ℕ) (hb : 1 ≤ b) :
    (finiteTerm z a b).value p = sequenceMass (rates a b).toFinset x := by sorry
theorem finite_edge_positive {σ : Type} (z : Expr σ) (p : σ → ℝ)
    {x : ℝ} (survive : z.value p = Real.exp (-x)) (hx : 0 < x)
    (a b : ℕ) (hb : 1 ≤ b) : 0 < (finiteTerm z a b).value p := by sorry
theorem probability_rows (t g : Tree) (length : Edge t → ℝ) :
    probability t g length =
      ((factors t true t).map fun row =>
        (countAt g row.1.2:ℝ) * row.2.value (fun s => Real.exp (-length s))).sum := by sorry
theorem necessary_row (t g : Tree) (length : Edge t → ℝ)
    (pos : ∀ s, 0 < length s) (beats : probability t t length < probability t g length) :
    ∃ y, (1,y) ∈ profiles true t ∧ countAt t y < countAt g y := by sorry
section
variable {I : Type} [Fintype I]
theorem mixture_exclusion (t : Tree) (gs : List Tree) (g : I → Tree) (m : I → ℕ)
    (present : ∀ i, g i ∈ gs) (nonzero : 0 < ∑ i, m i)
    (h : ∀ y, (1,y) ∈ profiles true t →
      (∑ i, m i * countAt (g i) y) ≤ (∑ i, m i) * countAt t y) : ¬Beats t gs := by sorry
end
theorem pair_multiplier (P Q x u z v : ℤ)
    (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) (prod : x*z ≤ u*v)
    (first : 0 < P → u*P ≤ x*(-Q)) (other : 0 < Q → v*Q ≤ z*(-P)) :
    u*P + x*Q ≤ 0 := by sorry
theorem six_upper_check :
    upperCertificate 6 4 = (945, 6, 0, 0) := by sorry
theorem seven_upper_check :
    upperCertificate 7 8 = (10395, 11, 1072, 0) := by sorry
theorem eight_four_cherry_upper_check :
    upperCertificate 8 13 (fun m => leafCount m % 2 == 0) = (1575, 2, 182, 0) := by sorry
theorem paired_unique_check :
    upperCertificate 8 12 (fun m => leafCount m % 2 == 0) = (1575, 2, 728, 1) := by sorry
theorem six_lower_check : familyCheck 6 sixFamily 0 = true := by sorry
theorem six_margin_check : familyCheck 6 sixFamily (mkRat 17 10000) = true := by sorry
theorem seven_lower_check : familyCheck 7 sevenFamily (mkRat 3 100000) = true := by sorry
theorem eight_lower_check : familyCheck 8 eightFamily (mkRat 6 1000000000) 10000 true = true := by sorry
theorem paired_lower_check :
    familyCheck 8 pairedFamily (mkRat 3 100000) 10000 true = true := by sorry
theorem eight_weighted_check : mixtureCheck = true := by sorry
namespace Comb
theorem exchange (p d r a : Nat) (tail : Nat → Nat) :
    step (p+d) r (step p (r+d) tail) a =
    step p (r+d) (step (p+d) r tail) a + (p+d+r)*d*tail (a+3) := by sorry
end Comb
namespace Comb
theorem score_positive (tail : Nat → Nat) (ht : ∀ a, 0 < tail a)
    (slots : List (Nat × Nat)) (weights : ∀ z ∈ slots, 0 < z.1) :
    ∀ a, 0 < score tail slots a := by sorry
end Comb
namespace Comb
theorem prefix_strict (slots : List (Nat × Nat))
    (weights : ∀ z ∈ slots, 0 < z.1) (f g : Nat → Nat) (h : ∀ a, f a < g a) :
    ∀ a, score f slots a < score g slots a := by sorry
end Comb
namespace Comb
theorem exchange_in_comb (pre post : List (Nat × Nat))
    (hp : ∀ z ∈ pre, 0 < z.1) (hs : ∀ z ∈ post, 0 < z.1)
    (tail : Nat → Nat) (ht : ∀ a, 0 < tail a)
    (p d r : Nat) (hd : 0 < d) (a : Nat) :
    score (step p (r+d) (step (p+d) r (score tail post))) pre a <
    score (step (p+d) r (step p (r+d) (score tail post))) pre a := by sorry
end Comb
namespace Comb
theorem bottom_symmetry (p q r s : Nat) (f : Nat → Nat) :
    base p q (step r s f) = base r s (step p q f) := by sorry
end Comb
namespace Comb
theorem sorted_unique_min {b : Nat} (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (xs ys : List Nat) (order : xs.Pairwise (· < ·)) (perm : xs.Perm ys)
    (valid : ∀ x ∈ xs, 0 < x ∧ x ≤ b) :
    xs = ys ∨ ∀ a, eval b f xs a < eval b f ys a := by sorry
end Comb
namespace Comb
theorem sorted_even_min {b : Nat} (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (xs ys : List Nat) (order : xs.Pairwise (· < ·)) (perm : xs.Perm ys)
    (valid : ∀ x ∈ xs, 0 < x ∧ x ≤ b) :
    sameBottom xs ys ∨ evenScore b f xs < evenScore b f ys := by sorry
end Comb
namespace Comb
theorem same_bottom_score {b : Nat} (f : Nat → Nat)
    (xs ys : List Nat) (same : sameBottom xs ys) :
    evenScore b f xs = evenScore b f ys := by sorry
end Comb
namespace Comb
theorem weighted_obstruction (rows : List (Nat × Nat × Nat × Nat))
    (blocked : ∀ z ∈ rows, z.2.1 + z.2.2.1 ≤ 2*z.2.2.2) :
    ((rows.map fun z => z.1*z.2.1).sum + (rows.map fun z => z.1*z.2.2.1).sum)
    ≤ 2*(rows.map fun z => z.1*z.2.2.2).sum := by sorry
end Comb
namespace Anchors
open Alignment
theorem signature_anchors (t : Alignment) (eq : signature false t = signature true t) :
    Anchored t := by sorry
end Anchors
namespace Anchors
open Alignment
theorem same_size (u : Alignment) : (leaves false u).length = (leaves true u).length := by sorry
end Anchors
namespace Anchors
open Alignment
theorem overlap_at_event (t u : Alignment) (h : Anchored t)
    (hu : u ∈ nodes t) (hi : internal u = true) : Overlap (leaves false u) (leaves true u) := by sorry
end Anchors
namespace Anchors
open Alignment
theorem matching_legal (t u pop : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (event : u ∈ nodes t) (isFork : internal u = true) (population : pop ∈ nodes t)
    (legal : leaves true u ⊆ leaves false pop) : leaves false u ⊆ leaves false pop := by sorry
end Anchors
namespace Anchors
open Alignment
theorem transfer (t : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (s : Schedule) (placed : WellPlaced t s) (fromRival : Legal true s) : Legal false s := by sorry
end Anchors
namespace Anchors
open Alignment
theorem history_count_le (t : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (schedules : List Schedule) (placed : ∀ s ∈ schedules, WellPlaced t s) :
    (schedules.filter (fun s => decide (Legal true s))).length ≤
    (schedules.filter (fun s => decide (Legal false s))).length := by sorry
end Anchors
namespace Anchors
open Alignment
theorem spans_root {l r pop : Alignment} (uniqueLabels : (leaves false (fork l r)).Nodup)
    (population : pop ∈ nodes (fork l r)) {rivalBlock : List Nat}
    (left : Overlap rivalBlock (leaves false l)) (right : Overlap rivalBlock (leaves false r))
    (legal : rivalBlock ⊆ leaves false pop) : pop = fork l r := by sorry
end Anchors
namespace Anchors
open Alignment
theorem signature_packing (families : List (List (List Nat))) (room : List (List Nat))
    (each : Nat) (mass : ∀ f ∈ families, f.length = each)
    (separate : families.flatten.Nodup) (fits : families.flatten ⊆ room) :
    families.length * each ≤ room.length := by sorry
end Anchors
theorem gap_stability (p q p' q' e d : ℝ) (gap : p+d ≤ q) (small : 2*e < d)
    (own : |p'-p| ≤ e) (rival : |q'-q| ≤ e) : p' < q' := by sorry
theorem growth_bounds (n k m b : ℕ) (hn : 1 ≤ n) (hb : 0 < b)
    (lo : k.factorial ≤ 2*m) (hi : m ≤ b^n * n^k) :
    (k:ℝ) * log n - 2*n ≤ log m ∧ log m ≤ (k:ℝ)*log n + n*log b := by sorry
theorem growth_rate (k m : ℕ → ℕ) (b : ℕ) (hb : 0 < b)
    (sandwich : ∀ᶠ n in atTop, (k n).factorial ≤ 2*m n ∧ m n ≤ b^n * n^(k n))
    (a : ℝ) (limit : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n => log (m n) / ((n:ℝ)*log n)) atTop (𝓝 a) := by sorry
theorem cherry_separation (p q c d : ℝ) (gap : p+d ≤ q) (positive : 0 ≤ d)
    (triple : c ≤ 1/3) :
    2*d/3 ≤ q*(1-p)*(1-c) - p*(1-q)*(1-c) := by sorry
theorem mutual_best {V : Type} (mate : V → V) (score : V → V → ℝ)
    (involutive : Function.Involutive mate)
    (single : ∀ i j, mate i = i → mate j = j → i = j)
    (margin : ∀ i, mate i ≠ i → ∀ j, j ≠ i → j ≠ mate i → score i j < score i (mate i))
    (a b : V) :
    (a ≠ b ∧ (∀ j, j ≠ a → j ≠ b → score a j < score a b) ∧
      (∀ j, j ≠ b → j ≠ a → score b j < score b a)) ↔ a ≠ b ∧ mate a = b := by sorry
theorem comparison_budget (a m δ d : ℝ) (ha : 0 < a) (hd : 0 < d) (hδ : 0 < δ)
    (size : 2 * log (a/δ) / d^2 ≤ m) :
    a * exp (-m*d^2/2) ≤ δ := by sorry
theorem swap_information (p q : ℝ) (hp : 1/10 ≤ p) (hp' : p ≤ 9/10)
    (hq : 1/10 ≤ q) (hq' : q ≤ 9/10) :
    p*log (p/q) + (1-p)*log ((1-p)/(1-q)) +
    (q*log (q/p) + (1-q)*log ((1-q)/(1-p))) ≤ 24*(q-p)^2 := by sorry
theorem fano_transfer (N m d error : ℝ) (many : 4*log 2 ≤ log N)
    (small : m*(24*d^2) ≤ log N / 4)
    (bound : 1-(m*(24*d^2)+log 2)/log N ≤ error+1/8) :
    1/4 < error := by sorry
theorem confidence_floor (δ m d : ℝ) (pos : 0 < δ) (small : δ ≤ 1/8)
    (bound : (1-4*δ)*log ((1-2*δ)/(2*δ)) ≤ m*(24*d^2)) :
    log (1/δ) / 4 ≤ m*(24*d^2) := by sorry
end WickedForests
