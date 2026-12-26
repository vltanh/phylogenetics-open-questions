import Mathlib

/-! Independent Palomar environment for the star-variance model. -/
namespace StarVarianceChallenge

-- BEGIN SHARED DEFINITIONS
/-!
Finite jump-chain and count experiments. No distribution table is assumed by
the merger counter. A quartet is recorded at the first merger involving two
of its four surviving lineages. Masks encode disjoint sets of original leaves.
-/

abbrev Table := Fin 3 → Fin 3 → ℚ
abbrev Counts := Fin 3 → ℕ

def zeroCounts : Counts := fun _ => 0

def inc (c : Counts) (i : Fin 3) : Counts :=
  fun j => if j = i then c j + 1 else c j

def uniform : Fin 3 → ℚ := fun _ => 1 / 3

/-- Choose one element, returning it and all remaining elements. -/
def picks : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | a :: xs => (a, xs) :: (picks xs).map (fun p => (p.1, a :: p.2))

/-- All unordered lineage pairs, each once, with their merged next forest. -/
def mergers : List ℕ → List (ℕ × ℕ × List ℕ)
  | [] => []
  | a :: xs =>
      (picks xs).map (fun p => (a, p.1, Nat.lor a p.1 :: p.2)) ++
      (mergers xs).map (fun p => (p.1, p.2.1, a :: p.2.2))

/-- Number of complete merger histories from k lineages. -/
def histories : ℕ → ℕ
  | 0 => 1
  | k + 1 => (if k = 0 then 1 else (k + 1).choose 2) * histories k

def quartetMask (q : List ℕ) : ℕ := q.foldl Nat.lor 0

/-- Four distinct one-bit masks in category order: 01|23, 02|13, 03|12. -/
def resolve (q : List ℕ) (a b : ℕ) : Option ℕ :=
  let x := Nat.land a (quartetMask q)
  let y := Nat.land b (quartetMask q)
  if x = 0 ∨ y = 0 then none else
  let p := Nat.lor x y
  if p = Nat.lor (q.getD 0 0) (q.getD 1 0) ∨
     p = Nat.lor (q.getD 2 0) (q.getD 3 0) then some 0 else
  if p = Nat.lor (q.getD 0 0) (q.getD 2 0) ∨
     p = Nat.lor (q.getD 1 0) (q.getD 3 0) then some 1 else some 2

def keepOrResolve (q : List ℕ) (old : Option ℕ) (a b : ℕ) : Option ℕ :=
  match old with
  | some c => some c
  | none => resolve q a b

def resolvedCount (xs : List ℕ) (x y : Option ℕ) (i j : ℕ) : ℕ :=
  if x = some i ∧ y = some j then histories xs.length else 0

/-- The early terminal multiplier counts every unobserved suffix. -/
def count : ℕ → List ℕ → List ℕ → List ℕ → Option ℕ → Option ℕ → ℕ → ℕ → ℕ
  | 0, _, _, xs, x, y, i, j => resolvedCount xs x y i j
  | k + 1, q, r, xs, x, y, i, j =>
      if x.isSome && y.isSome then resolvedCount xs x y i j else
      ((mergers xs).map (fun p =>
        count k q r p.2.2 (keepOrResolve q x p.1 p.2.1)
          (keepOrResolve r y p.1 p.2.1) i j)).sum

def q0 : List ℕ := [1, 2, 4, 8]
def r0 : List ℕ := [16, 32, 64, 128]
def r1 : List ℕ := [1, 16, 32, 64]
def r2 : List ℕ := [1, 2, 16, 32]
def r3 : List ℕ := [1, 2, 4, 16]

def initial (n : ℕ) : List ℕ := (List.range n).map (fun k => 2 ^ k)

def countTable (n : ℕ) (r : List ℕ) : List ℕ :=
  (List.range 3).flatMap (fun i => (List.range 3).map (fun j =>
    count (n - 1) q0 r (initial n) none none i j))

def computedLaw (n : ℕ) (r : List ℕ) : Table := fun i j =>
  ((countTable n r).getD (3 * i.val + j.val) 0 : ℚ) / (histories n : ℚ)

def joint0 : Table := fun _ _ => 1 / 9

def joint2 : Table :=
  ![![37/225, 19/225, 19/225], ![19/225, 28/225, 28/225],
    ![19/225, 28/225, 28/225]]

def joint3 : Table :=
  ![![1/5, 1/15, 1/15], ![1/15, 1/5, 1/15], ![1/15, 1/15, 1/5]]

def flag (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

def flagJoint : Fin 2 → Fin 2 → ℚ :=
  ![![37/225, 38/225], ![38/225, 112/225]]

def withinFlag (i : Fin 3) : ℚ := if i = 0 then 1 else 1/2

def sourceJoint2 : Table :=
  ![![5/33, 3/33, 3/33], ![3/33, 4/33, 4/33], ![3/33, 4/33, 4/33]]

def sourceJoint3 : Table :=
  ![![19/105, 8/105, 8/105], ![8/105, 19/105, 8/105],
    ![8/105, 8/105, 19/105]]

def multinomialCov : Table := fun i j => if i = j then 2/9 else -1/9

def crossCov (j : Table) : Table := fun a b => j a b - 1/9

def applyTable (j : Table) (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => ∑ k, j i k * v k

def contrast1 : Fin 3 → ℚ := ![2, -1, -1]
def contrast2 : Fin 3 → ℚ := ![0, 1, -1]

/-- Exact backward count recurrence. Rewards may be point-mass or outlier events. -/
def singleWalk (p : Fin 3 → ℚ) (f : Counts → ℚ) : ℕ → Counts → ℚ
  | 0, a => f a
  | m + 1, a => ∑ i, p i * singleWalk p f m (inc a i)

def pairWalk (j : Table) (f : Counts → Counts → ℚ) : ℕ → Counts → Counts → ℚ
  | 0, a, b => f a b
  | m + 1, a, b => ∑ i, ∑ k, j i k * pairWalk j f m (inc a i) (inc b k)

def pointMass (m : ℕ) (j : Table) (a b : Counts) : ℚ :=
  pairWalk j (fun x y => if x = a ∧ y = b then 1 else 0) m zeroCounts zeroCounts

def indicator (rule : Counts → Bool) (a : Counts) : ℚ := if rule a then 1 else 0

def outlierMean (m : ℕ) (rule : Counts → Bool) : ℚ :=
  singleWalk uniform (indicator rule) m zeroCounts

def outlierJoint (m : ℕ) (j : Table) (rule : Counts → Bool) : ℚ :=
  pairWalk j (fun a b => indicator rule a * indicator rule b) m zeroCounts zeroCounts

/-- Needed to aggregate arbitrary pairs by overlap size. -/
def SymmetricRule (rule : Counts → Bool) : Prop :=
  ∀ (e : Equiv.Perm (Fin 3)) (a : Counts), rule (a ∘ e) = rule a

/-- Pearson chi-squared tail at rational threshold t; on count total m>0 this
    is exactly (3/m)*sum(a_i^2)-m > t, with no numerical divisions. -/
def pearsonRule (m : ℕ) (t : ℚ) (a : Counts) : Bool :=
  decide (3 * (∑ i, (a i : ℚ)^2) - (m : ℚ)^2 > (m : ℚ)*t)

/-- Exact likelihood-ratio rejection at level alpha on uniform three-cell counts.
    When sum a_i=m this is G > -2 log(alpha), after exponentiating. -/
def gRule (m : ℕ) (α : ℚ) (a : Counts) : Bool :=
  decide (α * (3:ℚ)^m * (∏ i, (a i : ℚ)^(a i)) > (m:ℚ)^m)

def constantRule3 (a : Counts) : Bool :=
  decide (a 0 = 3 ∨ a 1 = 3 ∨ a 2 = 3)

/-- c2,c3 count overlap-2 and overlap-3 peers of one quartet. -/
def varianceNumerator (c2 c3 p b2 b3 : ℚ) : ℚ :=
  p * (1-p) + c2 * (b2-p^2) + c3 * (b3-p^2)

def secondNumerator (N c2 c3 α p b2 b3 : ℚ) : ℚ :=
  p + (N-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2) - 2*N*α*p + N*α^2

def starVariance (n : ℕ) (α p b2 b3 : ℚ) : ℚ :=
  varianceNumerator (3*((n:ℚ)-4)*((n:ℚ)-5)) (4*((n:ℚ)-4)) p b2 b3 / (α*(1-α))
/-- Expectation on an actual finite weighted sample space. -/
def expect {Ω : Type*} [Fintype Ω] (w f : Ω → ℚ) : ℚ := ∑ ω, w ω * f ω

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
/-- The even, nonconstant terms in the probabilists' Hermite covariance expansion.
    `a k` denotes the unnormalized coefficient of degree `2 * (k + 1)`.
    A Gaussian interpretation is not built into this definition: the comparison
    theorems explicitly require `HasSum` representations of the two covariances. -/
noncomputable def hermiteTerm (a : ℕ → ℝ) (rho : ℝ) (k : ℕ) : ℝ :=
  (a k) ^ 2 / (Nat.factorial (2 * (k + 1)) : ℝ) * rho ^ (2 * (k + 1))
-- END SHARED DEFINITIONS

theorem expect_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (f : I → Ω → ℚ) :
    expect w (fun ω => ∑ i, f i ω) = ∑ i, expect w (f i) := by
  sorry

theorem expect_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℚ) :
    expect w (fun ω => f ω + g ω) = expect w f + expect w g := by
  sorry

theorem expect_smul {Ω : Type*} [Fintype Ω] (w f : Ω → ℚ) (c : ℚ) :
    expect w (fun ω => c*f ω) = c*expect w f := by
  sorry

theorem expect_const {Ω : Type*} [Fintype Ω] (w : Ω → ℚ)
    (hw : (∑ ω, w ω) = 1) (c : ℚ) : expect w (fun _ => c) = c := by
  sorry

theorem expect_center_square {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℚ) (hw : (∑ ω, w ω) = 1) (c : ℚ) :
    expect w (fun ω => (X ω-c)^2) =
      expect w (fun ω => (X ω)^2) - 2*c*expect w X + c^2 := by
  sorry

theorem indicator_sum_mean {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p : ℚ)
    (hmean : ∀ i, expect w (Y i) = p) :
    expect w (fun ω => ∑ i, Y i ω) = (Fintype.card I : ℚ)*p := by
  sorry

theorem indicator_sum_second {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i) = p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => (∑ i, Y i ω)^2) =
      (Fintype.card I : ℚ) *
        (p + ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) := by
  sorry

theorem finite_indicator_variance {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (_hw_nonneg : ∀ ω, 0 ≤ w ω) (hw : (∑ ω, w ω)=1)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i)=p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => ((∑ i, Y i ω) - (Fintype.card I : ℚ)*p)^2) =
      (Fintype.card I : ℚ)*varianceNumerator c2 c3 p b2 b3 := by
  sorry

theorem finite_indicator_biased_second {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 α : ℚ)
    (_hw_nonneg : ∀ ω, 0 ≤ w ω) (hw : (∑ ω, w ω)=1)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i)=p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => ((∑ i, Y i ω) - (Fintype.card I : ℚ)*α)^2) =
      (Fintype.card I : ℚ) * (varianceNumerator c2 c3 p b2 b3 +
        (Fintype.card I : ℚ)*(p-α)^2) := by
  sorry

theorem overlap0_counts : countTable 8 r0 =
    [176400,176400,176400,176400,176400,176400,176400,176400,176400] := by
  sorry

theorem overlap1_counts : countTable 7 r1 =
    [6300,6300,6300,6300,6300,6300,6300,6300,6300] := by
  sorry

theorem overlap2_counts : countTable 6 r2 =
    [444,228,228,228,336,336,228,336,336] := by
  sorry

theorem overlap3_counts : countTable 5 r3 =
    [36,12,12,12,36,12,12,12,36] := by
  sorry

theorem history_totals :
    histories 5 = 180 ∧ histories 6 = 2700 ∧
    histories 7 = 56700 ∧ histories 8 = 1587600 := by
  sorry

theorem overlap0_law : computedLaw 8 r0 = joint0 := by
  sorry

theorem overlap1_law : computedLaw 7 r1 = joint0 := by
  sorry

theorem overlap2_law : computedLaw 6 r2 = joint2 := by
  sorry

theorem overlap3_law : computedLaw 5 r3 = joint3 := by
  sorry

theorem source_overlap2_incorrect : joint2 ≠ sourceJoint2 := by
  sorry

theorem source_overlap3_incorrect : joint3 ≠ sourceJoint3 := by
  sorry

theorem joint2_rows (i : Fin 3) : (∑ j, joint2 i j) = 1/3 := by
  sorry

theorem joint3_rows (i : Fin 3) : (∑ j, joint3 i j) = 1/3 := by
  sorry

theorem joint2_nonneg (i j : Fin 3) : 0 ≤ joint2 i j := by
  sorry

theorem joint3_nonneg (i j : Fin 3) : 0 ≤ joint3 i j := by
  sorry

theorem marginal_eigenvectors :
    applyTable multinomialCov contrast1 = (fun i => (1/3)*contrast1 i) ∧
    applyTable multinomialCov contrast2 = (fun i => (1/3)*contrast2 i) := by
  sorry

theorem overlap2_eigenvectors :
    applyTable (crossCov joint2) contrast1 = (fun i => (2/25)*contrast1 i) ∧
    applyTable (crossCov joint2) contrast2 = (fun _ => 0) := by
  sorry

theorem overlap3_eigenvectors :
    applyTable (crossCov joint3) contrast1 = (fun i => (2/15)*contrast1 i) ∧
    applyTable (crossCov joint3) contrast2 = (fun i => (2/15)*contrast2 i) := by
  sorry

theorem contrast_geometry :
    (∑ i, contrast1 i * contrast2 i) = 0 ∧
    (∑ i, (contrast1 i)^2) = 6 ∧ (∑ i, (contrast2 i)^2) = 2 := by
  sorry

theorem canonical_correlations :
    (2/25 : ℚ)/(1/3) = 6/25 ∧ (2/15 : ℚ)/(1/3) = 2/5 := by
  sorry

theorem overlap2_flag_factorization (i j : Fin 3) :
    joint2 i j = flagJoint (flag i) (flag j) * withinFlag i * withinFlag j := by
  sorry

theorem overlap3_refresh_factorization (i j : Fin 3) :
    joint3 i j = (if i = j then 2/15 else 0) + 1/15 := by
  sorry

theorem singleWalk_const (m : ℕ) (p : Fin 3 → ℚ)
    (hp : (∑ i, p i) = 1) (a : Counts) (c : ℚ) :
    singleWalk p (fun _ => c) m a = c := by
  sorry

theorem pairWalk_const (m : ℕ) (j : Table)
    (hj : (∑ i, ∑ k, j i k) = 1) (a b : Counts) (c : ℚ) :
    pairWalk j (fun _ _ => c) m a b = c := by
  sorry

theorem pairWalk_add (m : ℕ) (j : Table)
    (f g : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x y => f x y + g x y) m a b =
      pairWalk j f m a b + pairWalk j g m a b := by
  sorry

theorem pairWalk_nonneg (m : ℕ) (j : Table)
    (hj : ∀ i k, 0 ≤ j i k) (f : Counts → Counts → ℚ)
    (hf : ∀ x y, 0 ≤ f x y) (a b : Counts) : 0 ≤ pairWalk j f m a b := by
  sorry

theorem pairWalk_marginal (m : ℕ) (j : Table) (p : Fin 3 → ℚ)
    (hj : ∀ i, (∑ k, j i k) = p i) (f : Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x _ => f x) m a b = singleWalk p f m a := by
  sorry

theorem pairWalk_product (m : ℕ) (p q : Fin 3 → ℚ)
    (f g : Counts → ℚ) (a b : Counts) :
    pairWalk (fun i k => p i*q k) (fun x y => f x*g y) m a b =
      singleWalk p f m a * singleWalk q g m b := by
  sorry

theorem independent_outliers (m : ℕ) (rule : Counts → Bool) :
    outlierJoint m joint0 rule = (outlierMean m rule)^2 := by
  sorry

theorem overlap2_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint2 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  sorry

theorem overlap3_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint3 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  sorry

theorem overlap3_refresh_step (m : ℕ) (f : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk joint3 f (m+1) a b =
      (2/15)*(∑ i, pairWalk joint3 f m (inc a i) (inc b i)) +
      (1/15)*(∑ i, ∑ k, pairWalk joint3 f m (inc a i) (inc b k)) := by
  sorry

theorem pearson_symmetric (m : ℕ) (t : ℚ) : SymmetricRule (pearsonRule m t) := by
  sorry

theorem g_symmetric (m : ℕ) (α : ℚ) : SymmetricRule (gRule m α) := by
  sorry

theorem three_locus_g_rule (a b c : ℕ) (h : a+b+c=3) :
    gRule 3 (1/20) ![a,b,c] = constantRule3 ![a,b,c] := by
  sorry

theorem three_locus_pearson_iff (a b c : ℕ) (h : a+b+c=3)
    (t : ℚ) (ht : 2 ≤ t) (ht6 : t < 6) :
    3*((a:ℚ)^2+(b:ℚ)^2+(c:ℚ)^2)-9 > 3*t ↔ a=3 ∨ b=3 ∨ c=3 := by
  sorry

theorem published_g_three_locus_mean : outlierMean 3 (gRule 3 (1/20)) = 1/9 := by
  sorry

theorem published_g_three_locus_joint (j : Table) :
    outlierJoint 3 j (gRule 3 (1/20)) = outlierJoint 3 j constantRule3 := by
  sorry

theorem three_locus_mean : outlierMean 3 constantRule3 = 1/9 := by
  sorry

theorem three_locus_pair2 : outlierJoint 3 joint2 constantRule3 = 18433/1265625 := by
  sorry

theorem three_locus_pair3 : outlierJoint 3 joint3 constantRule3 = 29/1125 := by
  sorry

theorem second_moment_decomposition (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 =
      varianceNumerator c2 c3 p b2 b3 + N*(p-α)^2 := by
  sorry

theorem normalized_second_moment (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 / (α*(1-α)) =
      varianceNumerator c2 c3 p b2 b3 / (α*(1-α)) +
        N*(p-α)^2 / (α*(1-α)) := by
  sorry

theorem calibrated_variance (n : ℕ) (α v2 v3 : ℚ) (hα : α ≠ 0) (hα1 : α ≠ 1) :
    starVariance n α α (α^2+v2) (α^2+v3) =
      1 + (3*((n:ℚ)-4)*((n:ℚ)-5)*v2 + 4*((n:ℚ)-4)*v3)/(α*(1-α)) := by
  sorry

theorem first_series_coefficient_gaps :
    (1/2 : ℚ)*((6/25)^2-(2/11)^2) = 928/75625 ∧
    (2/5 : ℚ)^2-(11/35)^2 = 3/49 := by
  sorry

theorem six_leaf_orbit_sizes : balancedOrders.length = 15 ∧ caterpillarOrders.length = 90 := by
  sorry

theorem six_leaf_balanced_pair_counts :
    orbitTable balancedOrders balancedSplits = [3,1,1,1,2,2,1,2,2] := by
  sorry

theorem six_leaf_caterpillar_pair_counts :
    orbitTable caterpillarOrders caterpillarSplits = [14,8,8,8,11,11,8,11,11] := by
  sorry

theorem two_deme_certificates :
    ∀ k : Fin 7, duringCheck 6 (demeInitial k.val) (demeInitial (6-k.val)) = true := by
  sorry

theorem two_deme_coefficients : demeCoefficients = explicitDemeCoefficients := by
  sorry

theorem two_deme_polynomial (x : ℚ) : evalCoeff demeCoefficients x = balancedMass x := by
  sorry

theorem balanced_mass_gap (x : ℚ) :
    1/5-balancedMass x = (1-x^2)^3*(2-9*x^2-3*x^4)/320 := by
  sorry

theorem finite_time_witness :
    balancedMass (1/3) = 3895/19683 ∧
    1/5-balancedMass (1/3) = 208/98415 ∧
    demeCorrelation (1/3) = 23578/98415 ∧
    0 < demeCorrelation (1/3) ∧ demeCorrelation (1/3) < 6/25 := by
  sorry

theorem exchangeable_shape_mixture (b : ℚ) :
    (fun i j => b*balancedJoint i j + (1-b)*caterpillarJoint i j) =
      correlationJoint ((1+b)/5) := by
  sorry

theorem star_correlation_joint : correlationJoint (6/25) = joint2 := by
  sorry

theorem correlation_eigenvectors (r : ℚ) :
    applyTable (crossCov (correlationJoint r)) contrast1 = (fun i => (r/3)*contrast1 i) ∧
    applyTable (crossCov (correlationJoint r)) contrast2 = (fun _ => 0) := by
  sorry

theorem three_locus_joint_general (j : Table) :
    outlierJoint 3 j constantRule3 = ∑ i, ∑ k, (j i k)^3 := by
  sorry

theorem three_locus_joint_correlation (r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 = (r^3+6*r^2+2)/162 := by
  sorry

theorem three_locus_joint_gap (s r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 -
      outlierJoint 3 (correlationJoint s) constantRule3 =
      (r-s)*(r^2+r*s+s^2+6*(r+s))/162 := by
  sorry

theorem finite_outlier_variance_gap :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) -
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) = 2457763055567872/2444957193623956875 := by
  sorry

theorem finite_outlier_variance_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  sorry

theorem finite_outlier_biased_second_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) + 605/513 <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) + 605/513 := by
  sorry

theorem published_g_variance_gap :
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 joint2 (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) -
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) =
        2457763055567872/2444957193623956875 := by
  sorry

theorem six_leaf_gene_codes : geneCodes.length = 105 := by
  sorry

theorem six_leaf_gene_codes_nodup : geneCodes.Nodup := by
  sorry

theorem star_gene_weight_total : (geneCodes.map (geneWeight 3 2)).sum = 225 := by
  sorry

theorem deme_gene_weight_total : (geneCodes.map (geneWeight 11685 7894)).sum = 885735 := by
  sorry

theorem star_full_second_numerator : fullSecondNumerator 3 2 = 18832307625 := by
  sorry

theorem deme_full_second_numerator :
    fullSecondNumerator 11685 7894 = 1148661702486111027375 := by
  sorry

theorem actual_second_moment_gap :
    actualSecondMoment 3 2 - actualSecondMoment 11685 7894 =
      2457763055567872/2444957193623956875 := by
  sorry

theorem actual_second_moment_strict :
    actualSecondMoment 11685 7894 < actualSecondMoment 3 2 := by
  sorry

theorem all_taxa_gap_scaling (n : ℕ) (α p b2 b2' b3 : ℚ) :
    starVariance n α p b2 b3 - starVariance n α p b2' b3 =
      (((n:ℚ)-4)*((n:ℚ)-5)/2) *
        (starVariance 6 α p b2 b3 - starVariance 6 α p b2' b3) := by
  sorry

theorem star_full_first_numerator : fullFirstNumerator 3 2 = 18984375 := by
  sorry

theorem deme_full_first_numerator :
    fullFirstNumerator 11685 7894 = 1158137618032400625 := by
  sorry

theorem actual_means_agree : actualMean 3 2 = 5/3 ∧ actualMean 11685 7894 = 5/3 := by
  sorry

theorem actual_variance_gap :
    actualVariance 3 2 - actualVariance 11685 7894 =
      2457763055567872/2444957193623956875 := by
  sorry

theorem actual_variance_strict : actualVariance 11685 7894 < actualVariance 3 2 := by
  sorry

theorem all_taxa_table_variance_strict (n : ℕ) (hn : 6 ≤ n) :
    starVariance n (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3) (29/1125) <
    starVariance n (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  sorry

theorem hermiteTerm_nonneg (a : ℕ → ℝ) (rho : ℝ) (hrho : 0 ≤ rho) (k : ℕ) :
    0 ≤ hermiteTerm a rho k := by
  sorry

theorem hermiteTerm_mono (a : ℕ → ℝ) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (k : ℕ) :
    hermiteTerm a s k ≤ hermiteTerm a r k := by
  sorry

theorem hermiteTerm_zero (a : ℕ → ℝ) (rho : ℝ) :
    hermiteTerm a rho 0 = (a 0) ^ 2 / 2 * rho ^ 2 := by
  sorry

theorem hermite_series_gap (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs := by
  sorry

theorem hermite_series_strict (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (ha : 0 < a 0)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) : Cs < Cr := by
  sorry

theorem radial_tail_certificate (a : ℕ → ℝ) {c s r Cs Cr : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (hsr : s < r)
    (ha : a 0 = (c / 2) * Real.exp (-c / 2))
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    ((c / 2) * Real.exp (-c / 2)) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs ∧
      Cs < Cr := by
  sorry
end StarVarianceChallenge
