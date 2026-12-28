module

public import StarVariance.Defs

@[expose] public section
namespace StarVariance

inductive Shape where
  | leaf : Shape
  | fork : Shape → Shape → Shape
  deriving DecidableEq, Repr

open Shape

def shapePicks : List Shape → List (Shape × List Shape)
  | [] => []
  | t :: ts => (t,ts) :: (shapePicks ts).map (fun p => (p.1,t :: p.2))

def shapeMergers : List Shape → List (List Shape)
  | [] => []
  | t :: ts => (shapePicks ts).map (fun p => fork t p.1 :: p.2) ++
      (shapeMergers ts).map (fun ss => t :: ss)

def rootedCherries : Shape → ℕ
  | leaf => 0
  | fork a b => (if a = leaf ∧ b = leaf then 1 else 0) +
      rootedCherries a + rootedCherries b

def leafChild : Shape → Bool
  | leaf => false
  | fork a b => decide (a = leaf ∨ b = leaf)

/-- Suppress the degree-two root when counting unrooted cherries. -/
def unrootedBalanced (t : Shape) : Bool :=
  match t with
  | leaf => false
  | fork a b =>
      decide (rootedCherries t +
        (if a = leaf ∧ leafChild b then 1 else 0) +
        (if b = leaf ∧ leafChild a then 1 else 0) = 3)

/-- Kingman completion of an existing forest, with actual pair multiplicities. -/
def eventual : ℕ → List Shape → ℚ
  | 0, [t] => if unrootedBalanced t then 1 else 0
  | 0, _ => 0
  | _ + 1, [t] => if unrootedBalanced t then 1 else 0
  | k + 1, ts => ((shapeMergers ts).map (eventual k)).sum / (ts.length.choose 2 : ℚ)

abbrev Coeff := Fin 16 → ℚ

def deltaCoeff (k : ℕ) (v : ℚ) : Coeff := fun i => if i.val = k then v else 0

def demeRate (a b : List Shape) : ℕ := a.length.choose 2 + b.length.choose 2

def demeNext (a b : List Shape) : List (List Shape × List Shape) :=
  (shapeMergers a).map (fun c => (c,b)) ++
  (shapeMergers b).map (fun c => (a,c))

/-- First-event integral of c_r exp(-r T) against exp(-q t), at strictly lower r.
    The finite coefficient certificate below checks both its initial value and ODE. -/
def transferCoeff (q : ℕ) (c : Coeff) : Coeff := fun i =>
  if i.val < q then c i / ((q:ℚ)-(i.val:ℚ)) else
  if i.val = q then -∑ j, if j.val < q then c j / ((q:ℚ)-(j.val:ℚ)) else 0
  else 0

def during : ℕ → List Shape → List Shape → Coeff
  | 0, a, b => deltaCoeff 0 (eventual 6 (a ++ b))
  | k+1, a, b =>
      if demeRate a b = 0 then deltaCoeff 0 (eventual 6 (a ++ b)) else
      fun i => deltaCoeff (demeRate a b) (eventual 6 (a ++ b)) i +
        ((demeNext a b).map (fun p => transferCoeff (demeRate a b) (during k p.1 p.2) i)).sum

def duringCheck : ℕ → List Shape → List Shape → Bool
  | 0, a, b => decide (demeRate a b = 0)
  | k+1, a, b =>
      let c := during (k+1) a b
      decide ((∑ i, c i) = eventual 6 (a ++ b) ∧
        (∀ i, ((demeRate a b : ℚ)-(i.val:ℚ))*c i =
          ((demeNext a b).map (fun p => during k p.1 p.2 i)).sum) ∧
        (∀ i, demeRate a b < i.val → c i = 0)) &&
      (demeNext a b).all (fun p => duringCheck k p.1 p.2)

def demeInitial (k : ℕ) : List Shape := List.replicate k leaf

def demeCoefficients : Coeff := fun i =>
  ∑ k ∈ Finset.range 7, ((Nat.choose 6 k : ℚ)/64) *
    during 6 (demeInitial k) (demeInitial (6-k)) i

def explicitDemeCoefficients : Coeff := fun i =>
  if i.val=0 then 31/160 else if i.val=2 then 3/64 else
  if i.val=4 then -3/32 else if i.val=6 then 1/16 else
  if i.val=10 then -3/320 else 0

def evalCoeff (c : Coeff) (x : ℚ) : ℚ := ∑ i, c i * x^i.val

def balancedMass (x : ℚ) : ℚ :=
  31/160 + 3*x^2/64 - 3*x^4/32 + x^6/16 - 3*x^10/320

/-- The exchangeable six-leaf two-overlap law in its canonical correlation r. -/
def correlationJoint (r : ℚ) : Table :=
  ![![(1+2*r)/9, (1-r)/9, (1-r)/9],
    ![(1-r)/9, (2+r)/18, (2+r)/18],
    ![(1-r)/9, (2+r)/18, (2+r)/18]]

def demeCorrelation (x : ℚ) : ℚ := (1+balancedMass x)/5

/-- Uniform-labelled balanced and caterpillar joint tables, before mixing. -/
def balancedJoint : Table :=
  ![![3/15,1/15,1/15], ![1/15,2/15,2/15], ![1/15,2/15,2/15]]

def caterpillarJoint : Table :=
  ![![14/90,8/90,8/90], ![8/90,11/90,11/90], ![8/90,11/90,11/90]]

/-- Category of a two-element side of a quartet split. -/
def pairCategory (q : List ℕ) (p : ℕ) : Option ℕ :=
  if p=Nat.lor (q.getD 0 0) (q.getD 1 0) ∨ p=Nat.lor (q.getD 2 0) (q.getD 3 0)
    then some 0 else
  if p=Nat.lor (q.getD 0 0) (q.getD 2 0) ∨ p=Nat.lor (q.getD 1 0) (q.getD 3 0)
    then some 1 else
  if p=Nat.lor (q.getD 0 0) (q.getD 3 0) ∨ p=Nat.lor (q.getD 1 0) (q.getD 2 0)
    then some 2 else none

def quartetOnSplits (q : List ℕ) : List ℕ → Option ℕ
  | [] => none
  | s :: ss => match pairCategory q (Nat.land s (quartetMask q)) with
    | some i => some i
    | none => quartetOnSplits q ss

def pairMask (a b : ℕ) : ℕ := 2^a + 2^b

def balancedOrder : List ℕ → Bool
  | [a,b,c,d,e,f] => decide (a<b ∧ c<d ∧ e<f ∧
      pairMask a b < pairMask c d ∧ pairMask c d < pairMask e f)
  | _ => false

def caterpillarOrder : List ℕ → Bool
  | [a,b,_,_,e,f] => decide (a<b ∧ e<f ∧ pairMask a b < pairMask e f)
  | _ => false

def balancedSplits : List ℕ → List ℕ
  | [a,b,c,d,e,f] => [pairMask a b, pairMask c d, pairMask e f]
  | _ => []

def caterpillarSplits : List ℕ → List ℕ
  | [a,b,c,_,e,f] => [pairMask a b, pairMask a b + 2^c, pairMask e f]
  | _ => []

def balancedOrders : List (List ℕ) := (List.range 6).permutations.filter balancedOrder

def caterpillarOrders : List (List ℕ) := (List.range 6).permutations.filter caterpillarOrder

def orbitTable (orders : List (List ℕ)) (splits : List ℕ → List ℕ) : List ℕ :=
  (List.range 3).flatMap (fun i => (List.range 3).map (fun j =>
    (orders.filter (fun p => decide (quartetOnSplits q0 (splits p)=some i ∧
      quartetOnSplits r2 (splits p)=some j))).length))

def sixLeafQuartets : List (List ℕ) :=
  [[1,2,4,8],[1,2,4,16],[1,2,4,32],[1,2,8,16],[1,2,8,32],
   [1,2,16,32],[1,4,8,16],[1,4,8,32],[1,4,16,32],[1,8,16,32],
   [2,4,8,16],[2,4,8,32],[2,4,16,32],[2,8,16,32],[4,8,16,32]]

structure GeneCode where
  mask0 : ℕ
  mask1 : ℕ
  mask2 : ℕ
  balanced : Bool
  deriving DecidableEq, Repr

def encodeGene (isBalanced : Bool) (splits : List ℕ) : GeneCode :=
  let mask := fun c => ((sixLeafQuartets.zipIdx).map
    (fun qi => if quartetOnSplits qi.1 splits = some c then 2^qi.2 else 0)).sum
  ⟨mask 0, mask 1, mask 2, isBalanced⟩

def geneCodes : List GeneCode :=
  balancedOrders.map (fun p => encodeGene true (balancedSplits p)) ++
  caterpillarOrders.map (fun p => encodeGene false (caterpillarSplits p))

def countBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n%2 + countBits k (n/2)

/-- For three genes, published G rejects iff all three categories agree. -/
def outlierCount3 (a b c : GeneCode) : ℕ :=
  countBits 15 (Nat.lor
    (Nat.land a.mask0 (Nat.land b.mask0 c.mask0))
    (Nat.lor (Nat.land a.mask1 (Nat.land b.mask1 c.mask1))
      (Nat.land a.mask2 (Nat.land b.mask2 c.mask2))))

/-- Exactly (20*S-15)^2, including S=0 (natural subtraction cannot be used there). -/
def squareScore (S : ℕ) : ℕ := if S=0 then 225 else (20*S-15)^2

def geneWeight (wb wc : ℕ) (g : GeneCode) : ℕ := if g.balanced then wb else wc

/-- Exact second moment numerator on all 105^3 ordered independent gene triples. -/
def fullSecondNumerator (wb wc : ℕ) : ℕ :=
  (geneCodes.map (fun a => (geneCodes.map (fun b => (geneCodes.map (fun c =>
    geneWeight wb wc a * geneWeight wb wc b * geneWeight wb wc c *
      squareScore (outlierCount3 a b c))).sum)).sum)).sum

def fullFirstNumerator (wb wc : ℕ) : ℕ :=
  (geneCodes.map (fun a => (geneCodes.map (fun b => (geneCodes.map (fun c =>
    geneWeight wb wc a * geneWeight wb wc b * geneWeight wb wc c *
      outlierCount3 a b c)).sum)).sum)).sum

def actualMean (wb wc : ℕ) : ℚ :=
  (fullFirstNumerator wb wc : ℚ) / (15*wb+90*wc:ℕ)^3

def actualSecondMoment (wb wc : ℕ) : ℚ :=
  (fullSecondNumerator wb wc : ℚ) / (285 * (15*wb+90*wc:ℕ)^3)

def actualVariance (wb wc : ℕ) : ℚ :=
  actualSecondMoment wb wc - (20*actualMean wb wc-15)^2/285

end StarVariance
