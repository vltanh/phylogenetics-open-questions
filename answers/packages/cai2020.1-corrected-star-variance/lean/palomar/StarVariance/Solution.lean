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
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℚ) :
    expect w (fun ω => f ω + g ω) = expect w f + expect w g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_smul {Ω : Type*} [Fintype Ω] (w f : Ω → ℚ) (c : ℚ) :
    expect w (fun ω => c*f ω) = c*expect w f := by
  unfold expect
  calc
    (∑ ω, w ω*(c*f ω)) = ∑ ω, c*(w ω*f ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = c*(∑ ω, w ω*f ω) := by rw [Finset.mul_sum]

theorem expect_const {Ω : Type*} [Fintype Ω] (w : Ω → ℚ)
    (hw : (∑ ω, w ω) = 1) (c : ℚ) : expect w (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, hw, one_mul]

theorem expect_center_square {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℚ) (hw : (∑ ω, w ω) = 1) (c : ℚ) :
    expect w (fun ω => (X ω-c)^2) =
      expect w (fun ω => (X ω)^2) - 2*c*expect w X + c^2 := by
  have h : (fun ω => (X ω-c)^2) =
      (fun ω => (X ω)^2 + (-2*c)*X ω + c^2) := by funext ω; ring
  rw [h, expect_add, expect_add, expect_smul, expect_const w hw]
  ring

/-- The actual first moment of the sum of a finite family of indicators. -/
theorem indicator_sum_mean {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p : ℚ)
    (hmean : ∀ i, expect w (Y i) = p) :
    expect w (fun ω => ∑ i, Y i ω) = (Fintype.card I : ℚ)*p := by
  rw [expect_sum]
  simp only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Actual second moment. The row hypothesis records all off-diagonal joint
    moments; in the star application its three classes are overlap <=1, 2, 3. -/
theorem indicator_sum_second {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i) = p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => (∑ i, Y i ω)^2) =
      (Fintype.card I : ℚ) *
        (p + ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) := by
  have hsq (ω : Ω) : (∑ i, Y i ω)^2 = ∑ i, ∑ j, Y i ω*Y j ω := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hdiag (i : I) : expect w (fun ω => Y i ω*Y i ω) = p := by
    have hfun : (fun ω => Y i ω*Y i ω) = Y i := by
      funext ω
      simpa only [pow_two] using hindicator i ω
    rw [hfun, hmean]
  have hall (i : I) : (∑ j, expect w (fun ω => Y i ω*Y j ω)) =
      p + ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2) := by
    have hsplit : (∑ j, expect w (fun ω => Y i ω*Y j ω)) =
        expect w (fun ω => Y i ω*Y i ω) +
          ∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω) := by
      calc
        _ = ∑ j, ((if j=i then expect w (fun ω => Y i ω*Y i ω) else 0) +
              (if j=i then 0 else expect w (fun ω => Y i ω*Y j ω))) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : j=i
          · subst j; simp
          · simp [h]
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [hsplit, hdiag, hrow]
    ring
  calc
    _ = expect w (fun ω => ∑ i, ∑ j, Y i ω*Y j ω) := by
      congr 1
      funext ω
      exact hsq ω
    _ = ∑ i, ∑ j, expect w (fun ω => Y i ω*Y j ω) := by
      rw [expect_sum]
      simp_rw [expect_sum]
    _ = _ := by simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Theorem 4: variance derived from actual finite-probability indicators. -/
theorem finite_indicator_variance {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (_hw_nonneg : ∀ ω, 0 ≤ w ω) (hw : (∑ ω, w ω)=1)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i)=p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => ((∑ i, Y i ω) - (Fintype.card I : ℚ)*p)^2) =
      (Fintype.card I : ℚ)*varianceNumerator c2 c3 p b2 b3 := by
  rw [expect_center_square w _ hw,
      indicator_sum_mean w Y p hmean,
      indicator_sum_second w Y p c2 c3 b2 b3 hindicator hmean hrow]
  unfold varianceNumerator
  ring

/-- α-centred second moment, including the exact finite-locus bias term. -/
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
  rw [expect_center_square w _ hw,
      indicator_sum_mean w Y p hmean,
      indicator_sum_second w Y p c2 c3 b2 b3 hindicator hmean hrow]
  unfold varianceNumerator
  ring

set_option maxHeartbeats 0
set_option maxRecDepth 1000000


private def excluded (x : Option ℕ) (i : ℕ) : Bool :=
  match x with
  | none => false
  | some a => decide (a ≠ i)

private theorem keep_excluded (q : List ℕ) (x : Option ℕ) (i a b : ℕ)
    (hx : excluded x i = true) : excluded (keepOrResolve q x a b) i = true := by
  cases x <;> simp_all [excluded, keepOrResolve]

private theorem count_excluded (q r : List ℕ) (i j k : ℕ) (xs : List ℕ)
    (x y : Option ℕ) (h : excluded x i = true ∨ excluded y j = true) :
    count k q r xs x y i j = 0 := by
  have hn (a b : Option ℕ) (ha : excluded a i = true ∨ excluded b j = true) :
      ¬ (a = some i ∧ b = some j) := by
    rintro ⟨rfl,rfl⟩
    simp [excluded] at ha
  induction k generalizing xs x y with
  | zero => simp [count, resolvedCount, hn x y h]
  | succ k ih =>
    rw [count]
    split
    · simp [resolvedCount, hn x y h]
    · have hz (p : ℕ × ℕ × List ℕ) : count k q r p.2.2
          (keepOrResolve q x p.1 p.2.1) (keepOrResolve r y p.1 p.2.1) i j = 0 := by
        have h' := h.imp (keep_excluded q x i p.1 p.2.1) (keep_excluded r y j p.1 p.2.1)
        exact ih _ _ _ h'
      simp [hz]

private def cellCount : ℕ → List ℕ → List ℕ → List ℕ → Option ℕ → Option ℕ → ℕ → ℕ → ℕ
  | 0, _, _, xs, x, y, i, j => resolvedCount xs x y i j
  | k + 1, q, r, xs, x, y, i, j =>
      if excluded x i || excluded y j then 0 else
      if x.isSome && y.isSome then resolvedCount xs x y i j else
      ((mergers xs).map (fun p =>
        cellCount k q r p.2.2 (keepOrResolve q x p.1 p.2.1)
          (keepOrResolve r y p.1 p.2.1) i j)).sum

private theorem count_eq_cellCount (k : ℕ) (q r xs : List ℕ)
    (x y : Option ℕ) (i j : ℕ) :
    count k q r xs x y i j = cellCount k q r xs x y i j := by
  induction k generalizing xs x y with
  | zero => rfl
  | succ k ih =>
    rw [cellCount]
    split
    · rename_i h
      exact count_excluded q r i j (k+1) xs x y (Bool.or_eq_true_iff.mp h)
    · rw [count]
      simp only [ih]

private theorem disjoint_cell_0_0 :
    count 7 q0 r0 (initial 8) none none 0 0 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_0_1 :
    count 7 q0 r0 (initial 8) none none 0 1 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_0_2 :
    count 7 q0 r0 (initial 8) none none 0 2 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_1_0 :
    count 7 q0 r0 (initial 8) none none 1 0 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_1_1 :
    count 7 q0 r0 (initial 8) none none 1 1 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_1_2 :
    count 7 q0 r0 (initial 8) none none 1 2 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_2_0 :
    count 7 q0 r0 (initial 8) none none 2 0 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_2_1 :
    count 7 q0 r0 (initial 8) none none 2 1 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_2_2 :
    count 7 q0 r0 (initial 8) none none 2 2 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

/-- Uniform-pair history counts for disjoint quartets. -/
theorem overlap0_counts : countTable 8 r0 =
    [176400,176400,176400,176400,176400,176400,176400,176400,176400] := by
  simp only [countTable, show List.range 3 = [0,1,2] by decide, List.flatMap_cons,
    List.map_cons, List.map_nil, List.flatMap_nil, List.cons_append, List.nil_append,
    Nat.reduceSub, disjoint_cell_0_0, disjoint_cell_0_1, disjoint_cell_0_2,
    disjoint_cell_1_0, disjoint_cell_1_1, disjoint_cell_1_2,
    disjoint_cell_2_0, disjoint_cell_2_1, disjoint_cell_2_2]

theorem overlap1_counts : countTable 7 r1 =
    [6300,6300,6300,6300,6300,6300,6300,6300,6300] := by
  simp only [countTable, count_eq_cellCount]
  decide +kernel

theorem overlap2_counts : countTable 6 r2 =
    [444,228,228,228,336,336,228,336,336] := by
  decide +kernel

theorem overlap3_counts : countTable 5 r3 =
    [36,12,12,12,36,12,12,12,36] := by
  decide +kernel

theorem history_totals :
    histories 5 = 180 ∧ histories 6 = 2700 ∧
    histories 7 = 56700 ∧ histories 8 = 1587600 := by decide +kernel

theorem overlap0_law : computedLaw 8 r0 = joint0 := by
  funext i j
  unfold computedLaw
  rw [overlap0_counts, history_totals.2.2.2]
  fin_cases i <;> fin_cases j <;> norm_num [joint0]

theorem overlap1_law : computedLaw 7 r1 = joint0 := by
  funext i j
  unfold computedLaw
  rw [overlap1_counts, history_totals.2.2.1]
  fin_cases i <;> fin_cases j <;> norm_num [joint0]

theorem overlap2_law : computedLaw 6 r2 = joint2 := by
  funext i j
  unfold computedLaw
  rw [overlap2_counts, history_totals.2.1]
  fin_cases i <;> fin_cases j <;> norm_num [joint2]

theorem overlap3_law : computedLaw 5 r3 = joint3 := by
  funext i j
  unfold computedLaw
  rw [overlap3_counts, history_totals.1]
  fin_cases i <;> fin_cases j <;> norm_num [joint3]

theorem source_overlap2_incorrect : joint2 ≠ sourceJoint2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [joint2, sourceJoint2] at h00

theorem source_overlap3_incorrect : joint3 ≠ sourceJoint3 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [joint3, sourceJoint3] at h00

/- Theorem 2: complete contrast-space covariance algebra. -/
theorem joint2_rows (i : Fin 3) : (∑ j, joint2 i j) = 1/3 := by
  fin_cases i <;> norm_num [joint2, Fin.sum_univ_succ]

theorem joint3_rows (i : Fin 3) : (∑ j, joint3 i j) = 1/3 := by
  fin_cases i <;> norm_num [joint3, Fin.sum_univ_succ]

theorem joint2_nonneg (i j : Fin 3) : 0 ≤ joint2 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [joint2]

theorem joint3_nonneg (i j : Fin 3) : 0 ≤ joint3 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [joint3]

theorem marginal_eigenvectors :
    applyTable multinomialCov contrast1 = (fun i => (1/3)*contrast1 i) ∧
    applyTable multinomialCov contrast2 = (fun i => (1/3)*contrast2 i) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, multinomialCov, contrast1, contrast2, Fin.sum_univ_succ]

theorem overlap2_eigenvectors :
    applyTable (crossCov joint2) contrast1 = (fun i => (2/25)*contrast1 i) ∧
    applyTable (crossCov joint2) contrast2 = (fun _ => 0) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, crossCov, joint2, contrast1, contrast2, Fin.sum_univ_succ]

theorem overlap3_eigenvectors :
    applyTable (crossCov joint3) contrast1 = (fun i => (2/15)*contrast1 i) ∧
    applyTable (crossCov joint3) contrast2 = (fun i => (2/15)*contrast2 i) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, crossCov, joint3, contrast1, contrast2, Fin.sum_univ_succ]

theorem contrast_geometry :
    (∑ i, contrast1 i * contrast2 i) = 0 ∧
    (∑ i, (contrast1 i)^2) = 6 ∧ (∑ i, (contrast2 i)^2) = 2 := by
  norm_num [contrast1, contrast2, Fin.sum_univ_succ]

theorem canonical_correlations :
    (2/25 : ℚ)/(1/3) = 6/25 ∧ (2/15 : ℚ)/(1/3) = 2/5 := by norm_num

theorem overlap2_flag_factorization (i j : Fin 3) :
    joint2 i j = flagJoint (flag i) (flag j) * withinFlag i * withinFlag j := by
  fin_cases i <;> fin_cases j <;> norm_num [joint2, flagJoint, flag, withinFlag]

theorem overlap3_refresh_factorization (i j : Fin 3) :
    joint3 i j = (if i = j then 2/15 else 0) + 1/15 := by
  fin_cases i <;> fin_cases j <;> norm_num [joint3]

/- Theorem 3: exact finite-locus count experiment, for every number of loci. -/
theorem singleWalk_const (m : ℕ) (p : Fin 3 → ℚ)
    (hp : (∑ i, p i) = 1) (a : Counts) (c : ℚ) :
    singleWalk p (fun _ => c) m a = c := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
      simp only [singleWalk]
      simp_rw [ih]
      rw [← Finset.sum_mul, hp, one_mul]

theorem pairWalk_const (m : ℕ) (j : Table)
    (hj : (∑ i, ∑ k, j i k) = 1) (a b : Counts) (c : ℚ) :
    pairWalk j (fun _ _ => c) m a b = c := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk]
      simp_rw [ih, ← Finset.sum_mul]
      rw [hj, one_mul]

theorem pairWalk_add (m : ℕ) (j : Table)
    (f g : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x y => f x y + g x y) m a b =
      pairWalk j f m a b + pairWalk j g m a b := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk]
      simp_rw [ih, mul_add, Finset.sum_add_distrib]

theorem pairWalk_nonneg (m : ℕ) (j : Table)
    (hj : ∀ i k, 0 ≤ j i k) (f : Counts → Counts → ℚ)
    (hf : ∀ x y, 0 ≤ f x y) (a b : Counts) : 0 ≤ pairWalk j f m a b := by
  induction m generalizing a b with
  | zero => exact hf a b
  | succ m ih =>
      simp only [pairWalk]
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (hj i k) (ih (inc a i) (inc b k))

theorem pairWalk_marginal (m : ℕ) (j : Table) (p : Fin 3 → ℚ)
    (hj : ∀ i, (∑ k, j i k) = p i) (f : Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x _ => f x) m a b = singleWalk p f m a := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk, singleWalk]
      simp_rw [ih, ← Finset.sum_mul, hj]

theorem pairWalk_product (m : ℕ) (p q : Fin 3 → ℚ)
    (f g : Counts → ℚ) (a b : Counts) :
    pairWalk (fun i k => p i*q k) (fun x y => f x*g y) m a b =
      singleWalk p f m a * singleWalk q g m b := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk, singleWalk]
      simp_rw [ih]
      simp only [Fin.sum_univ_succ]
      ring

theorem independent_outliers (m : ℕ) (rule : Counts → Bool) :
    outlierJoint m joint0 rule = (outlierMean m rule)^2 := by
  have h : joint0 = (fun i k => uniform i * uniform k) := by
    funext i k
    norm_num [joint0, uniform]
  unfold outlierJoint outlierMean
  rw [h, pairWalk_product, pow_two]

theorem overlap2_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint2 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  exact pairWalk_marginal m joint2 uniform (fun i => joint2_rows i)
    (indicator rule) zeroCounts zeroCounts

theorem overlap3_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint3 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  exact pairWalk_marginal m joint3 uniform (fun i => joint3_rows i)
    (indicator rule) zeroCounts zeroCounts

theorem overlap3_refresh_step (m : ℕ) (f : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk joint3 f (m+1) a b =
      (2/15)*(∑ i, pairWalk joint3 f m (inc a i) (inc b i)) +
      (1/15)*(∑ i, ∑ k, pairWalk joint3 f m (inc a i) (inc b k)) := by
  simp only [pairWalk, Fin.sum_univ_succ]
  norm_num [joint3]
  <;> ring

theorem pearson_symmetric (m : ℕ) (t : ℚ) : SymmetricRule (pearsonRule m t) := by
  intro e a
  have h : (∑ i, ((a ∘ e) i : ℚ)^2) = ∑ i, (a i : ℚ)^2 := by
    simpa only [Function.comp_apply] using Equiv.sum_comp e (fun i => (a i : ℚ)^2)
  unfold pearsonRule
  rw [h]

theorem g_symmetric (m : ℕ) (α : ℚ) : SymmetricRule (gRule m α) := by
  intro e a
  have h : (∏ i, ((a ∘ e) i : ℚ)^((a ∘ e) i)) = ∏ i, (a i : ℚ)^(a i) := by
    simpa only [Function.comp_apply] using Equiv.prod_comp e (fun i => (a i : ℚ)^(a i))
  unfold gRule
  rw [h]

theorem three_locus_g_rule (a b c : ℕ) (h : a+b+c=3) :
    gRule 3 (1/20) ![a,b,c] = constantRule3 ![a,b,c] := by
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [gRule, constantRule3, Fin.prod_univ_succ] at *

theorem three_locus_pearson_iff (a b c : ℕ) (h : a+b+c=3)
    (t : ℚ) (ht : 2 ≤ t) (ht6 : t < 6) :
    3*((a:ℚ)^2+(b:ℚ)^2+(c:ℚ)^2)-9 > 3*t ↔ a=3 ∨ b=3 ∨ c=3 := by
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *
  all_goals linarith

theorem published_g_three_locus_mean : outlierMean 3 (gRule 3 (1/20)) = 1/9 := by decide +kernel

theorem published_g_three_locus_joint (j : Table) :
    outlierJoint 3 j (gRule 3 (1/20)) = outlierJoint 3 j constantRule3 := by
  norm_num [outlierJoint, pairWalk, indicator, gRule, constantRule3,
    zeroCounts, inc, Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem three_locus_mean : outlierMean 3 constantRule3 = 1/9 := by decide +kernel

theorem three_locus_pair2 : outlierJoint 3 joint2 constantRule3 = 18433/1265625 := by decide +kernel

theorem three_locus_pair3 : outlierJoint 3 joint3 constantRule3 = 29/1125 := by decide +kernel

/- Theorem 4: exact second moment and bias correction. Parameters are the actual
   one- and two-quartet event probabilities, with the indicated overlap counts. -/
theorem second_moment_decomposition (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 =
      varianceNumerator c2 c3 p b2 b3 + N*(p-α)^2 := by
  unfold secondNumerator varianceNumerator
  ring

theorem normalized_second_moment (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 / (α*(1-α)) =
      varianceNumerator c2 c3 p b2 b3 / (α*(1-α)) +
        N*(p-α)^2 / (α*(1-α)) := by
  rw [second_moment_decomposition, add_div]

theorem calibrated_variance (n : ℕ) (α v2 v3 : ℚ) (hα : α ≠ 0) (hα1 : α ≠ 1) :
    starVariance n α α (α^2+v2) (α^2+v3) =
      1 + (3*((n:ℚ)-4)*((n:ℚ)-5)*v2 + 4*((n:ℚ)-4)*v3)/(α*(1-α)) := by
  have h : α*(1-α) ≠ 0 := mul_ne_zero hα (sub_ne_zero.mpr (Ne.symm hα1))
  unfold starVariance varianceNumerator
  field_simp [h]
  <;> ring

theorem first_series_coefficient_gaps :
    (1/2 : ℚ)*((6/25)^2-(2/11)^2) = 928/75625 ∧
    (2/5 : ℚ)^2-(11/35)^2 = 3/49 := by norm_num

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private def balancedRepresentatives : List (List ℕ) :=
    [[0,1,2,3,4,5], [1,2,0,3,4,5], [0,2,1,3,4,5], [2,3,1,4,0,5], [1,2,3,4,0,5],
    [1,3,2,4,0,5], [0,1,2,4,3,5], [1,2,0,4,3,5], [0,2,1,4,3,5], [0,3,2,4,1,5],
    [0,2,3,4,1,5], [2,3,0,4,1,5], [0,3,1,4,2,5], [0,1,3,4,2,5], [1,3,0,4,2,5]]

private theorem balanced_orders_eq : balancedOrders = balancedRepresentatives := by
  unfold balancedOrders
  rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil]
  decide +kernel

private def caterpillarRepresentatives : List (List ℕ) :=
    [[0,1,2,3,4,5], [1,2,0,3,4,5], [0,2,1,3,4,5], [2,3,1,0,4,5], [1,3,2,0,4,5],
    [1,2,3,0,4,5], [0,3,1,2,4,5], [0,1,3,2,4,5], [1,3,0,2,4,5], [0,3,2,1,4,5],
    [0,2,3,1,4,5], [2,3,0,1,4,5], [3,4,2,1,0,5], [2,4,3,1,0,5], [2,3,4,1,0,5],
    [2,3,1,4,0,5], [1,4,2,3,0,5], [1,2,4,3,0,5], [1,2,3,4,0,5], [2,4,1,3,0,5],
    [1,4,3,2,0,5], [1,3,4,2,0,5], [1,3,2,4,0,5], [3,4,1,2,0,5], [0,4,1,2,3,5],
    [0,1,4,2,3,5], [0,1,2,4,3,5], [1,4,0,2,3,5], [1,4,2,0,3,5], [1,2,4,0,3,5],
    [1,2,0,4,3,5], [0,4,2,1,3,5], [0,2,4,1,3,5], [0,2,1,4,3,5], [2,4,0,1,3,5],
    [2,4,1,0,3,5], [0,4,3,2,1,5], [0,3,4,2,1,5], [0,3,2,4,1,5], [3,4,0,2,1,5],
    [3,4,2,0,1,5], [0,4,2,3,1,5], [0,2,4,3,1,5], [0,2,3,4,1,5], [2,4,0,3,1,5],
    [2,4,3,0,1,5], [2,3,4,0,1,5], [2,3,0,4,1,5], [0,4,3,1,2,5], [0,3,4,1,2,5],
    [0,3,1,4,2,5], [3,4,0,1,2,5], [3,4,1,0,2,5], [0,4,1,3,2,5], [0,1,4,3,2,5],
    [0,1,3,4,2,5], [1,4,0,3,2,5], [1,4,3,0,2,5], [1,3,4,0,2,5], [1,3,0,4,2,5],
    [0,1,5,2,3,4], [0,1,2,5,3,4], [1,2,5,0,3,4], [1,2,0,5,3,4], [1,2,5,3,0,4],
    [1,2,3,5,0,4], [0,2,5,1,3,4], [0,2,1,5,3,4], [0,3,5,2,1,4], [0,3,2,5,1,4],
    [0,2,5,3,1,4], [0,2,3,5,1,4], [2,3,5,0,1,4], [2,3,0,5,1,4], [2,3,5,1,0,4],
    [2,3,1,5,0,4], [0,3,5,1,2,4], [0,3,1,5,2,4], [0,1,5,3,2,4], [0,1,3,5,2,4],
    [1,3,5,0,2,4], [1,3,0,5,2,4], [1,3,5,2,0,4], [1,3,2,5,0,4], [0,1,5,4,2,3],
    [0,1,4,5,2,3], [1,2,5,4,0,3], [1,2,4,5,0,3], [0,2,5,4,1,3], [0,2,4,5,1,3]]

private theorem caterpillar_orders_eq : caterpillarOrders = caterpillarRepresentatives := by
  unfold caterpillarOrders
  rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil]
  decide +kernel

private def codedGenes : List GeneCode :=
    [⟨29503,0,3264,true⟩, ⟨32544,216,7,true⟩, ⟨29664,3079,24,true⟩,
    ⟨16385,12298,4084,true⟩, ⟨7240,0,25527,true⟩, ⟨8194,19521,5052,true⟩,
    ⟨2239,26176,4352,true⟩, ⟨7312,25376,79,true⟩, ⟨2512,29199,1056,true⟩,
    ⟨514,17660,14593,true⟩, ⟨1480,55,31232,true⟩, ⟨16385,820,15562,true⟩,
    ⟨516,14810,17441,true⟩, ⟨1151,6528,25088,true⟩, ⟨8196,8097,16474,true⟩,
    ⟨32767,0,0,false⟩, ⟨32760,0,7,false⟩, ⟨32760,7,0,false⟩,
    ⟨29473,0,3294,false⟩, ⟨29472,3073,222,false⟩, ⟨32544,0,223,false⟩,
    ⟨29478,3288,1,false⟩, ⟨29503,3264,0,false⟩, ⟨29478,3265,24,false⟩,
    ⟨29472,222,3073,false⟩, ⟨29664,31,3072,false⟩, ⟨29473,30,3264,false⟩,
    ⟨1099,0,31668,false⟩, ⟨11,17472,15284,false⟩, ⟨16395,0,16372,false⟩,
    ⟨28673,0,4094,false⟩, ⟨2048,28746,1973,false⟩, ⟨7168,24648,951,false⟩,
    ⟨31744,0,1023,false⟩, ⟨2050,25672,5045,false⟩, ⟨64,14347,18356,false⟩,
    ⟨8256,7171,17340,false⟩, ⟨28672,3073,1022,false⟩, ⟨1096,6147,25524,false⟩,
    ⟨2197,29472,1098,false⟩, ⟨2239,29440,1088,false⟩, ⟨7679,25088,0,false⟩,
    ⟨2197,29450,1120,false⟩, ⟨2192,29258,1317,false⟩, ⟨7312,25160,295,false⟩,
    ⟨7672,25088,7,false⟩, ⟨2192,26405,4170,false⟩, ⟨2512,26151,4104,false⟩,
    ⟨7672,25095,0,false⟩, ⟨2194,26213,4360,false⟩, ⟨2194,26184,4389,false⟩,
    ⟨1024,948,30795,false⟩, ⟨1536,508,30723,false⟩, ⟨17152,254,15361,false⟩,
    ⟨1096,436,31235,false⟩, ⟨1099,52,31616,false⟩, ⟨128,18229,14410,false⟩,
    ⟨448,17975,14344,false⟩, ⟨17344,63,15360,false⟩, ⟨130,18037,14600,false⟩,
    ⟨11,17524,15232,false⟩, ⟨16395,52,16320,false⟩, ⟨17153,62,15552,false⟩,
    ⟨1028,7088,24651,false⟩, ⟨1540,6648,24579,false⟩, ⟨8742,7640,16385,false⟩,
    ⟨1100,6576,25091,false⟩, ⟨1100,6531,25136,false⟩, ⟨21,15264,17482,false⟩,
    ⟨63,15232,17472,false⟩, ⟨8767,7616,16384,false⟩, ⟨21,15242,17504,false⟩,
    ⟨68,14731,17968,false⟩, ⟨8260,7555,16952,false⟩, ⟨8742,7617,16408,false⟩,
    ⟨1151,0,31616,false⟩, ⟨7679,0,25088,false⟩, ⟨7240,432,25095,false⟩,
    ⟨7672,0,25095,false⟩, ⟨7168,944,24655,false⟩, ⟨31744,800,223,false⟩,
    ⟨1480,6151,25136,false⟩, ⟨7672,7,25088,false⟩, ⟨2560,28890,1317,false⟩,
    ⟨17152,12510,3105,false⟩, ⟨448,14351,17968,false⟩, ⟨17344,12319,3104,false⟩,
    ⟨16405,13066,3296,false⟩, ⟨17153,12318,3296,false⟩, ⟨16405,13088,3274,false⟩,
    ⟨28673,800,3294,false⟩, ⟨2562,25816,4389,false⟩, ⟨8742,19672,4353,false⟩,
    ⟨63,17472,15232,false⟩, ⟨8767,19648,4352,false⟩, ⟨8322,20069,4376,false⟩,
    ⟨8742,19649,4376,false⟩, ⟨8320,20261,4186,false⟩, ⟨28672,3873,222,false⟩,
    ⟨16447,0,16320,false⟩, ⟨16447,13056,3264,false⟩, ⟨7680,504,24583,false⟩,
    ⟨7680,24792,295,false⟩, ⟨8640,7175,16952,false⟩, ⟨8640,20007,4120,false⟩]

private theorem gene_codes_eq : geneCodes = codedGenes := by
  unfold geneCodes
  rw [balanced_orders_eq, caterpillar_orders_eq]
  decide +kernel

theorem six_leaf_orbit_sizes : balancedOrders.length = 15 ∧ caterpillarOrders.length = 90 := by
  rw [balanced_orders_eq, caterpillar_orders_eq]
  decide +kernel

theorem six_leaf_balanced_pair_counts :
    orbitTable balancedOrders balancedSplits = [3,1,1,1,2,2,1,2,2] := by
  rw [balanced_orders_eq]
  decide +kernel

theorem six_leaf_caterpillar_pair_counts :
    orbitTable caterpillarOrders caterpillarSplits = [14,8,8,8,11,11,8,11,11] := by
  rw [caterpillar_orders_eq]
  decide +kernel

/-- A forest certificate specifies the full coefficient function and verifies the
backward equation at the forest and all of its successors. -/
private def ValidState (k : ℕ) (a b : List Shape) (c : Coeff) : Prop :=
  during k a b = c ∧ duringCheck k a b = true

private def ValidNext (k : ℕ) (ps : List (List Shape × List Shape)) (cs : List Coeff) : Prop :=
  ps.map (fun p => during k p.1 p.2) = cs ∧
    ps.all (fun p => duringCheck k p.1 p.2) = true

private theorem valid_nil (k : ℕ) : ValidNext k [] [] := ⟨rfl,rfl⟩

private theorem valid_cons {k : ℕ} {a b : List Shape} {c : Coeff}
    {ps : List (List Shape × List Shape)} {cs : List Coeff}
    (head : ValidState k a b c) (tail : ValidNext k ps cs) :
    ValidNext k ((a,b)::ps) (c::cs) := by
  simp only [ValidNext, List.map_cons, head.1, tail.1, List.all_cons,
    head.2, tail.2, Bool.and_self, and_self]

/-- Local recurrence, initial value, coefficient identities and support. The
successor list retains each pair choice even when its forests coincide. -/
private def StepCheck (q : ℕ) (v : ℚ) (cs : List Coeff) (c : Coeff) : Prop :=
  (∀ i, (if q = 0 then deltaCoeff 0 v i else
      deltaCoeff q v i + (cs.map (fun t => transferCoeff q t i)).sum) = c i) ∧
  (∑ i, c i) = v ∧
  (∀ i, ((q:ℚ)-(i.val:ℚ))*c i = (cs.map (fun t => t i)).sum) ∧
  (∀ i, q < i.val → c i = 0)

private theorem valid_step {k : ℕ} {a b : List Shape} {cs : List Coeff}
    {q : ℕ} {v : ℚ} {c : Coeff}
    (rate : demeRate a b = q) (terminal : eventual 6 (a ++ b) = v)
    (children : ValidNext k (demeNext a b) cs) (check : StepCheck q v cs c) :
    ValidState (k+1) a b c := by
  have val : during (k+1) a b = c := by
    funext i
    rw [during, rate, terminal, ← check.1 i, ← children.1, List.map_map]
    split_ifs <;> rfl
  refine ⟨val, ?_⟩
  rw [duringCheck]
  simp only [val, terminal, rate, children.2, Bool.and_true, decide_eq_true_eq]
  refine ⟨check.2.1, ?_, check.2.2.2⟩
  intro i
  rw [check.2.2.1 i, ← children.1, List.map_map]
  rfl

private def sample0 : Coeff := fun i =>
  0

private def sample1 : Coeff := fun i =>
  if i.val = 0 then 1 else 0

private def sample2 : Coeff := fun i =>
  if i.val = 0 then 1/3 else 0

private def sample3 : Coeff := fun i =>
  if i.val = 0 then 1/5 else 0

private def sample4 : Coeff := fun i =>
  if i.val = 0 then 1/6 else if i.val = 6 then 1/30 else 0

private def sample5 : Coeff := fun i =>
  if i.val = 0 then 1/6 else if i.val = 6 then 1/12 else if i.val = 10 then -1/20 else 0

private def sample6 : Coeff := fun i =>
  if i.val = 0 then 1/3 else if i.val = 6 then -2/15 else 0

private def sample7 : Coeff := fun i =>
  if i.val = 0 then 1 else if i.val = 2 then -2/3 else 0

private def sample8 : Coeff := fun i =>
  if i.val = 0 then 1/3 else if i.val = 2 then -1/3 else if i.val = 4 then 1/5 else 0

private def sample9 : Coeff := fun i =>
  if i.val = 0 then 1/3 else if i.val = 2 then -2/5 else if i.val = 4 then 2/5 else if i.val = 6 then -2/15 else 0

private def sample10 : Coeff := fun i =>
  if i.val = 2 then 1/3 else 0

private def sample11 : Coeff := fun i =>
  if i.val = 2 then 1/2 else if i.val = 4 then -3/10 else 0

private def sample12 : Coeff := fun i =>
  if i.val = 2 then 3/4 else if i.val = 4 then -9/10 else if i.val = 6 then 7/20 else 0

private theorem equations0 : StepCheck 0 (0) [] sample0 := by
  unfold StepCheck
  decide +kernel

private theorem equations1 : StepCheck 1 (0) [sample0] sample0 := by
  unfold StepCheck
  decide +kernel

private theorem equations2 : StepCheck 3 (0) [sample0,sample0,sample0] sample0 := by
  unfold StepCheck
  decide +kernel

private theorem equations3 : StepCheck 6 (0) [sample0,sample0,sample0,sample0,sample0,sample0] sample0 := by
  unfold StepCheck
  decide +kernel

private theorem equations4 : StepCheck 0 (1) [] sample1 := by
  unfold StepCheck
  decide +kernel

private theorem equations5 : StepCheck 1 (1) [sample1] sample1 := by
  unfold StepCheck
  decide +kernel

private theorem equations6 : StepCheck 3 (1) [sample1,sample1,sample1] sample1 := by
  unfold StepCheck
  decide +kernel

private theorem equations7 : StepCheck 6 (1/3) [sample1,sample0,sample0,sample0,sample0,sample1] sample2 := by
  unfold StepCheck
  decide +kernel

private theorem equations8 : StepCheck 6 (1/3) [sample0,sample1,sample0,sample0,sample1,sample0] sample2 := by
  unfold StepCheck
  decide +kernel

private theorem equations9 : StepCheck 6 (1/3) [sample0,sample0,sample1,sample1,sample0,sample0] sample2 := by
  unfold StepCheck
  decide +kernel

private theorem equations10 : StepCheck 10 (1/5) [sample0,sample0,sample0,sample0,sample2,sample2,sample2,sample2,sample2,sample2] sample3 := by
  unfold StepCheck
  decide +kernel

private theorem equations11 : StepCheck 10 (1/5) [sample0,sample2,sample2,sample2,sample0,sample0,sample0,sample2,sample2,sample2] sample3 := by
  unfold StepCheck
  decide +kernel

private theorem equations12 : StepCheck 10 (1/5) [sample2,sample0,sample2,sample2,sample0,sample2,sample2,sample0,sample0,sample2] sample3 := by
  unfold StepCheck
  decide +kernel

private theorem equations13 : StepCheck 10 (1/5) [sample2,sample2,sample0,sample2,sample2,sample0,sample2,sample0,sample2,sample0] sample3 := by
  unfold StepCheck
  decide +kernel

private theorem equations14 : StepCheck 10 (1/5) [sample2,sample2,sample2,sample0,sample2,sample2,sample0,sample2,sample0,sample0] sample3 := by
  unfold StepCheck
  decide +kernel

private theorem equations15 : StepCheck 15 (1/5) [sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3,sample3] sample3 := by
  unfold StepCheck
  decide +kernel

private theorem equations16 : StepCheck 3 (1/3) [sample1,sample0,sample0] sample2 := by
  unfold StepCheck
  decide +kernel

private theorem equations17 : StepCheck 3 (1/3) [sample0,sample1,sample0] sample2 := by
  unfold StepCheck
  decide +kernel

private theorem equations18 : StepCheck 6 (1/5) [sample0,sample0,sample0,sample2,sample2,sample2] sample4 := by
  unfold StepCheck
  decide +kernel

private theorem equations19 : StepCheck 3 (1/3) [sample0,sample0,sample1] sample2 := by
  unfold StepCheck
  decide +kernel

private theorem equations20 : StepCheck 6 (1/5) [sample0,sample2,sample2,sample0,sample0,sample2] sample4 := by
  unfold StepCheck
  decide +kernel

private theorem equations21 : StepCheck 6 (1/5) [sample2,sample0,sample2,sample0,sample2,sample0] sample4 := by
  unfold StepCheck
  decide +kernel

private theorem equations22 : StepCheck 6 (1/5) [sample2,sample2,sample0,sample2,sample0,sample0] sample4 := by
  unfold StepCheck
  decide +kernel

private theorem equations23 : StepCheck 10 (1/5) [sample4,sample4,sample4,sample4,sample4,sample4,sample4,sample4,sample4,sample4] sample5 := by
  unfold StepCheck
  decide +kernel

private theorem equations24 : StepCheck 6 (1/5) [sample2,sample2,sample2,sample2,sample2,sample2] sample6 := by
  unfold StepCheck
  decide +kernel

private theorem equations25 : StepCheck 2 (0) [sample0,sample0] sample0 := by
  unfold StepCheck
  decide +kernel

private theorem equations26 : StepCheck 2 (1/3) [sample1,sample1] sample7 := by
  unfold StepCheck
  decide +kernel

private theorem equations27 : StepCheck 4 (1/5) [sample2,sample0,sample0,sample7] sample8 := by
  unfold StepCheck
  decide +kernel

private theorem equations28 : StepCheck 4 (1/5) [sample2,sample0,sample7,sample0] sample8 := by
  unfold StepCheck
  decide +kernel

private theorem equations29 : StepCheck 4 (1/5) [sample2,sample7,sample0,sample0] sample8 := by
  unfold StepCheck
  decide +kernel

private theorem equations30 : StepCheck 7 (1/5) [sample6,sample8,sample8,sample8,sample8,sample8,sample8] sample9 := by
  unfold StepCheck
  decide +kernel

private theorem equations31 : StepCheck 2 (1/3) [sample0,sample0] sample10 := by
  unfold StepCheck
  decide +kernel

private theorem equations32 : StepCheck 4 (1/5) [sample0,sample10,sample10,sample10] sample11 := by
  unfold StepCheck
  decide +kernel

private theorem equations33 : StepCheck 4 (1/5) [sample10,sample10,sample10,sample0] sample11 := by
  unfold StepCheck
  decide +kernel

private theorem equations34 : StepCheck 6 (1/5) [sample11,sample11,sample11,sample11,sample11,sample11] sample12 := by
  unfold StepCheck
  decide +kernel

private theorem equations35 : StepCheck 4 (1/5) [sample0,sample0,sample7,sample2] sample8 := by
  unfold StepCheck
  decide +kernel

private theorem equations36 : StepCheck 4 (1/5) [sample0,sample7,sample0,sample2] sample8 := by
  unfold StepCheck
  decide +kernel

private theorem equations37 : StepCheck 4 (1/5) [sample7,sample0,sample0,sample2] sample8 := by
  unfold StepCheck
  decide +kernel

private theorem equations38 : StepCheck 7 (1/5) [sample8,sample8,sample8,sample8,sample8,sample8,sample6] sample9 := by
  unfold StepCheck
  decide +kernel

open Shape

private theorem point0 : ValidState 1 [] [(fork (fork (fork (fork (fork leaf leaf) leaf) leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point1 : ValidState 2 [] [(fork (fork (fork (fork leaf leaf) leaf) leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point0 (valid_nil 1)) equations1

private theorem point2 : ValidState 1 [] [(fork (fork (fork (fork leaf leaf) leaf) leaf) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point3 : ValidState 2 [] [(fork (fork (fork leaf leaf) leaf) leaf),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point2 (valid_nil 1)) equations1

private theorem point4 : ValidState 3 [] [(fork (fork (fork leaf leaf) leaf) leaf),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point1 (valid_cons point1 (valid_cons point3 (valid_nil 2)))) equations2

private theorem point5 : ValidState 1 [] [(fork (fork (fork (fork leaf leaf) leaf) (fork leaf leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point6 : ValidState 2 [] [(fork (fork (fork leaf leaf) leaf) (fork leaf leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point5 (valid_nil 1)) equations1

private theorem point7 : ValidState 1 [] [(fork (fork (fork leaf leaf) leaf) (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point8 : ValidState 2 [] [(fork (fork leaf leaf) leaf),(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point7 (valid_nil 1)) equations1

private theorem point9 : ValidState 3 [] [(fork (fork leaf leaf) leaf),(fork leaf leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point6 (valid_cons point3 (valid_cons point8 (valid_nil 2)))) equations2

private theorem point10 : ValidState 1 [] [(fork (fork (fork leaf leaf) leaf) (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point11 : ValidState 2 [] [(fork (fork leaf leaf) leaf),(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point10 (valid_nil 1)) equations1

private theorem point12 : ValidState 3 [] [(fork (fork leaf leaf) leaf),leaf,(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point3 (valid_cons point6 (valid_cons point11 (valid_nil 2)))) equations2

private theorem point13 : ValidState 4 [] [(fork (fork leaf leaf) leaf),leaf,leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point4 (valid_cons point4 (valid_cons point4 (valid_cons point9 (valid_cons point9 (valid_cons point12 (valid_nil 3))))))) equations3

private theorem point14 : ValidState 1 [] [(fork (fork (fork (fork leaf leaf) (fork leaf leaf)) leaf) leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point15 : ValidState 2 [] [(fork (fork (fork leaf leaf) (fork leaf leaf)) leaf),leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point14 (valid_nil 1)) equations5

private theorem point16 : ValidState 1 [] [(fork (fork (fork leaf leaf) (fork leaf leaf)) (fork leaf leaf))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point17 : ValidState 2 [] [(fork (fork leaf leaf) (fork leaf leaf)),(fork leaf leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point16 (valid_nil 1)) equations5

private theorem point18 : ValidState 3 [] [(fork (fork leaf leaf) (fork leaf leaf)),leaf,leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point15 (valid_cons point15 (valid_cons point17 (valid_nil 2)))) equations6

private theorem point19 : ValidState 1 [] [(fork (fork (fork leaf leaf) (fork (fork leaf leaf) leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point20 : ValidState 2 [] [(fork (fork leaf leaf) (fork (fork leaf leaf) leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point19 (valid_nil 1)) equations1

private theorem point21 : ValidState 1 [] [(fork (fork leaf leaf) (fork (fork (fork leaf leaf) leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point22 : ValidState 2 [] [(fork leaf leaf),(fork (fork (fork leaf leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point21 (valid_nil 1)) equations1

private theorem point23 : ValidState 3 [] [(fork leaf leaf),(fork (fork leaf leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point20 (valid_cons point8 (valid_cons point22 (valid_nil 2)))) equations2

private theorem point24 : ValidState 1 [] [(fork (fork leaf leaf) (fork (fork leaf leaf) (fork leaf leaf)))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point25 : ValidState 2 [] [(fork leaf leaf),(fork (fork leaf leaf) (fork leaf leaf))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point24 (valid_nil 1)) equations5

private theorem point26 : ValidState 3 [] [(fork leaf leaf),(fork leaf leaf),(fork leaf leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point17 (valid_cons point17 (valid_cons point25 (valid_nil 2)))) equations6

private theorem point27 : ValidState 4 [] [(fork leaf leaf),(fork leaf leaf),leaf,leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point18 (valid_cons point9 (valid_cons point9 (valid_cons point23 (valid_cons point23 (valid_cons point26 (valid_nil 3))))))) equations7

private theorem point28 : ValidState 1 [] [(fork (fork (fork leaf leaf) (fork leaf (fork leaf leaf))) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point29 : ValidState 2 [] [(fork (fork leaf leaf) (fork leaf (fork leaf leaf))),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point28 (valid_nil 1)) equations1

private theorem point30 : ValidState 1 [] [(fork (fork leaf leaf) (fork (fork leaf (fork leaf leaf)) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point31 : ValidState 2 [] [(fork leaf leaf),(fork (fork leaf (fork leaf leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point30 (valid_nil 1)) equations1

private theorem point32 : ValidState 3 [] [(fork leaf leaf),(fork leaf (fork leaf leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point29 (valid_cons point11 (valid_cons point31 (valid_nil 2)))) equations2

private theorem point33 : ValidState 1 [] [(fork (fork leaf leaf) (fork leaf (fork (fork leaf leaf) leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point34 : ValidState 2 [] [(fork leaf leaf),(fork leaf (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point33 (valid_nil 1)) equations1

private theorem point35 : ValidState 3 [] [(fork leaf leaf),leaf,(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point8 (valid_cons point20 (valid_cons point34 (valid_nil 2)))) equations2

private theorem point36 : ValidState 4 [] [(fork leaf leaf),leaf,(fork leaf leaf),leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point9 (valid_cons point18 (valid_cons point12 (valid_cons point32 (valid_cons point26 (valid_cons point35 (valid_nil 3))))))) equations8

private theorem point37 : ValidState 1 [] [(fork (fork leaf leaf) (fork leaf (fork leaf (fork leaf leaf))))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point38 : ValidState 2 [] [(fork leaf leaf),(fork leaf (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point37 (valid_nil 1)) equations1

private theorem point39 : ValidState 3 [] [(fork leaf leaf),leaf,(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point11 (valid_cons point29 (valid_cons point38 (valid_nil 2)))) equations2

private theorem point40 : ValidState 4 [] [(fork leaf leaf),leaf,leaf,(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point12 (valid_cons point12 (valid_cons point18 (valid_cons point26 (valid_cons point32 (valid_cons point39 (valid_nil 3))))))) equations9

private theorem point41 : ValidState 5 [] [(fork leaf leaf),leaf,leaf,leaf,leaf] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point13 (valid_cons point13 (valid_cons point13 (valid_cons point13 (valid_cons point27 (valid_cons point27 (valid_cons point27 (valid_cons point36 (valid_cons point36 (valid_cons point40 (valid_nil 4))))))))))) equations10

private theorem point42 : ValidState 1 [] [(fork (fork (fork (fork leaf (fork leaf leaf)) leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point43 : ValidState 2 [] [(fork (fork (fork leaf (fork leaf leaf)) leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point42 (valid_nil 1)) equations1

private theorem point44 : ValidState 1 [] [(fork (fork (fork leaf (fork leaf leaf)) leaf) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point45 : ValidState 2 [] [(fork (fork leaf (fork leaf leaf)) leaf),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point44 (valid_nil 1)) equations1

private theorem point46 : ValidState 3 [] [(fork (fork leaf (fork leaf leaf)) leaf),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point43 (valid_cons point43 (valid_cons point45 (valid_nil 2)))) equations2

private theorem point47 : ValidState 1 [] [(fork (fork (fork leaf (fork leaf leaf)) (fork leaf leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point48 : ValidState 2 [] [(fork (fork leaf (fork leaf leaf)) (fork leaf leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point47 (valid_nil 1)) equations1

private theorem point49 : ValidState 1 [] [(fork (fork leaf (fork leaf leaf)) (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point50 : ValidState 2 [] [(fork leaf (fork leaf leaf)),(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point49 (valid_nil 1)) equations1

private theorem point51 : ValidState 3 [] [(fork leaf (fork leaf leaf)),(fork leaf leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point48 (valid_cons point45 (valid_cons point50 (valid_nil 2)))) equations2

private theorem point52 : ValidState 1 [] [(fork (fork leaf (fork leaf leaf)) (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point53 : ValidState 2 [] [(fork leaf (fork leaf leaf)),(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point52 (valid_nil 1)) equations1

private theorem point54 : ValidState 3 [] [(fork leaf (fork leaf leaf)),leaf,(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point45 (valid_cons point48 (valid_cons point53 (valid_nil 2)))) equations2

private theorem point55 : ValidState 4 [] [(fork leaf (fork leaf leaf)),leaf,leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point46 (valid_cons point46 (valid_cons point46 (valid_cons point51 (valid_cons point51 (valid_cons point54 (valid_nil 3))))))) equations3

private theorem point56 : ValidState 1 [] [(fork (fork (fork leaf (fork (fork leaf leaf) leaf)) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point57 : ValidState 2 [] [(fork (fork leaf (fork (fork leaf leaf) leaf)) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point56 (valid_nil 1)) equations1

private theorem point58 : ValidState 1 [] [(fork (fork leaf (fork (fork leaf leaf) leaf)) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point59 : ValidState 2 [] [(fork leaf (fork (fork leaf leaf) leaf)),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point58 (valid_nil 1)) equations1

private theorem point60 : ValidState 3 [] [(fork leaf (fork (fork leaf leaf) leaf)),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point57 (valid_cons point57 (valid_cons point59 (valid_nil 2)))) equations2

private theorem point61 : ValidState 1 [] [(fork (fork leaf (fork (fork (fork leaf leaf) leaf) leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point62 : ValidState 2 [] [(fork leaf (fork (fork (fork leaf leaf) leaf) leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point61 (valid_nil 1)) equations1

private theorem point63 : ValidState 1 [] [(fork leaf (fork (fork (fork (fork leaf leaf) leaf) leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point64 : ValidState 2 [] [leaf,(fork (fork (fork (fork leaf leaf) leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point63 (valid_nil 1)) equations1

private theorem point65 : ValidState 3 [] [leaf,(fork (fork (fork leaf leaf) leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point62 (valid_cons point22 (valid_cons point64 (valid_nil 2)))) equations2

private theorem point66 : ValidState 1 [] [(fork leaf (fork (fork (fork leaf leaf) leaf) (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point67 : ValidState 2 [] [leaf,(fork (fork (fork leaf leaf) leaf) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point66 (valid_nil 1)) equations1

private theorem point68 : ValidState 3 [] [leaf,(fork (fork leaf leaf) leaf),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point59 (valid_cons point50 (valid_cons point67 (valid_nil 2)))) equations2

private theorem point69 : ValidState 4 [] [leaf,(fork (fork leaf leaf) leaf),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point60 (valid_cons point23 (valid_cons point23 (valid_cons point65 (valid_cons point65 (valid_cons point68 (valid_nil 3))))))) equations3

private theorem point70 : ValidState 1 [] [(fork (fork leaf (fork (fork leaf leaf) (fork leaf leaf))) leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point71 : ValidState 2 [] [(fork leaf (fork (fork leaf leaf) (fork leaf leaf))),leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point70 (valid_nil 1)) equations5

private theorem point72 : ValidState 1 [] [(fork leaf (fork (fork (fork leaf leaf) (fork leaf leaf)) leaf))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point73 : ValidState 2 [] [leaf,(fork (fork (fork leaf leaf) (fork leaf leaf)) leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point72 (valid_nil 1)) equations5

private theorem point74 : ValidState 3 [] [leaf,(fork (fork leaf leaf) (fork leaf leaf)),leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point71 (valid_cons point25 (valid_cons point73 (valid_nil 2)))) equations6

private theorem point75 : ValidState 1 [] [(fork leaf (fork (fork leaf leaf) (fork (fork leaf leaf) leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point76 : ValidState 2 [] [leaf,(fork (fork leaf leaf) (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point75 (valid_nil 1)) equations1

private theorem point77 : ValidState 3 [] [leaf,(fork leaf leaf),(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point50 (valid_cons point59 (valid_cons point76 (valid_nil 2)))) equations2

private theorem point78 : ValidState 4 [] [leaf,(fork leaf leaf),(fork leaf leaf),leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point51 (valid_cons point51 (valid_cons point26 (valid_cons point74 (valid_cons point68 (valid_cons point77 (valid_nil 3))))))) equations9

private theorem point79 : ValidState 1 [] [(fork (fork leaf (fork leaf (fork leaf leaf))) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point80 : ValidState 2 [] [(fork leaf (fork leaf (fork leaf leaf))),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point79 (valid_nil 1)) equations1

private theorem point81 : ValidState 1 [] [(fork leaf (fork (fork leaf leaf) (fork leaf (fork leaf leaf))))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point82 : ValidState 2 [] [leaf,(fork (fork leaf leaf) (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point81 (valid_nil 1)) equations1

private theorem point83 : ValidState 3 [] [leaf,(fork leaf leaf),(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point53 (valid_cons point80 (valid_cons point82 (valid_nil 2)))) equations2

private theorem point84 : ValidState 4 [] [leaf,(fork leaf leaf),leaf,(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point54 (valid_cons point26 (valid_cons point51 (valid_cons point68 (valid_cons point74 (valid_cons point83 (valid_nil 3))))))) equations8

private theorem point85 : ValidState 5 [] [leaf,(fork leaf leaf),leaf,leaf,leaf] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point55 (valid_cons point27 (valid_cons point27 (valid_cons point27 (valid_cons point69 (valid_cons point69 (valid_cons point69 (valid_cons point78 (valid_cons point78 (valid_cons point84 (valid_nil 4))))))))))) equations11

private theorem point86 : ValidState 1 [] [(fork (fork (fork leaf (fork leaf (fork leaf leaf))) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point87 : ValidState 2 [] [(fork (fork leaf (fork leaf (fork leaf leaf))) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point86 (valid_nil 1)) equations1

private theorem point88 : ValidState 3 [] [(fork leaf (fork leaf (fork leaf leaf))),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point87 (valid_cons point87 (valid_cons point80 (valid_nil 2)))) equations2

private theorem point89 : ValidState 1 [] [(fork (fork leaf (fork (fork leaf (fork leaf leaf)) leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point90 : ValidState 2 [] [(fork leaf (fork (fork leaf (fork leaf leaf)) leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point89 (valid_nil 1)) equations1

private theorem point91 : ValidState 1 [] [(fork leaf (fork (fork (fork leaf (fork leaf leaf)) leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point92 : ValidState 2 [] [leaf,(fork (fork (fork leaf (fork leaf leaf)) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point91 (valid_nil 1)) equations1

private theorem point93 : ValidState 3 [] [leaf,(fork (fork leaf (fork leaf leaf)) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point90 (valid_cons point31 (valid_cons point92 (valid_nil 2)))) equations2

private theorem point94 : ValidState 1 [] [(fork leaf (fork (fork leaf (fork leaf leaf)) (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point95 : ValidState 2 [] [leaf,(fork (fork leaf (fork leaf leaf)) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point94 (valid_nil 1)) equations1

private theorem point96 : ValidState 3 [] [leaf,(fork leaf (fork leaf leaf)),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point80 (valid_cons point53 (valid_cons point95 (valid_nil 2)))) equations2

private theorem point97 : ValidState 4 [] [leaf,(fork leaf (fork leaf leaf)),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point88 (valid_cons point32 (valid_cons point32 (valid_cons point93 (valid_cons point93 (valid_cons point96 (valid_nil 3))))))) equations3

private theorem point98 : ValidState 1 [] [(fork (fork leaf (fork leaf (fork (fork leaf leaf) leaf))) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point99 : ValidState 2 [] [(fork leaf (fork leaf (fork (fork leaf leaf) leaf))),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point98 (valid_nil 1)) equations1

private theorem point100 : ValidState 1 [] [(fork leaf (fork (fork leaf (fork (fork leaf leaf) leaf)) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point101 : ValidState 2 [] [leaf,(fork (fork leaf (fork (fork leaf leaf) leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point100 (valid_nil 1)) equations1

private theorem point102 : ValidState 3 [] [leaf,(fork leaf (fork (fork leaf leaf) leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point99 (valid_cons point34 (valid_cons point101 (valid_nil 2)))) equations2

private theorem point103 : ValidState 1 [] [(fork leaf (fork leaf (fork (fork (fork leaf leaf) leaf) leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point104 : ValidState 2 [] [leaf,(fork leaf (fork (fork (fork leaf leaf) leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point103 (valid_nil 1)) equations1

private theorem point105 : ValidState 3 [] [leaf,leaf,(fork (fork (fork leaf leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point22 (valid_cons point62 (valid_cons point104 (valid_nil 2)))) equations2

private theorem point106 : ValidState 4 [] [leaf,leaf,(fork (fork leaf leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point23 (valid_cons point60 (valid_cons point35 (valid_cons point102 (valid_cons point77 (valid_cons point105 (valid_nil 3))))))) equations3

private theorem point107 : ValidState 1 [] [(fork leaf (fork leaf (fork (fork leaf leaf) (fork leaf leaf))))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point108 : ValidState 2 [] [leaf,(fork leaf (fork (fork leaf leaf) (fork leaf leaf)))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point107 (valid_nil 1)) equations5

private theorem point109 : ValidState 3 [] [leaf,leaf,(fork (fork leaf leaf) (fork leaf leaf))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point25 (valid_cons point71 (valid_cons point108 (valid_nil 2)))) equations6

private theorem point110 : ValidState 4 [] [leaf,leaf,(fork leaf leaf),(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point26 (valid_cons point54 (valid_cons point54 (valid_cons point96 (valid_cons point96 (valid_cons point109 (valid_nil 3))))))) equations7

private theorem point111 : ValidState 5 [] [leaf,leaf,(fork leaf leaf),leaf,leaf] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point27 (valid_cons point55 (valid_cons point36 (valid_cons point36 (valid_cons point97 (valid_cons point78 (valid_cons point78 (valid_cons point106 (valid_cons point106 (valid_cons point110 (valid_nil 4))))))))))) equations12

private theorem point112 : ValidState 1 [] [(fork (fork leaf (fork leaf (fork leaf (fork leaf leaf)))) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point113 : ValidState 2 [] [(fork leaf (fork leaf (fork leaf (fork leaf leaf)))),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point112 (valid_nil 1)) equations1

private theorem point114 : ValidState 1 [] [(fork leaf (fork (fork leaf (fork leaf (fork leaf leaf))) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point115 : ValidState 2 [] [leaf,(fork (fork leaf (fork leaf (fork leaf leaf))) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point114 (valid_nil 1)) equations1

private theorem point116 : ValidState 3 [] [leaf,(fork leaf (fork leaf (fork leaf leaf))),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point113 (valid_cons point38 (valid_cons point115 (valid_nil 2)))) equations2

private theorem point117 : ValidState 1 [] [(fork leaf (fork leaf (fork (fork leaf (fork leaf leaf)) leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point118 : ValidState 2 [] [leaf,(fork leaf (fork (fork leaf (fork leaf leaf)) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point117 (valid_nil 1)) equations1

private theorem point119 : ValidState 3 [] [leaf,leaf,(fork (fork leaf (fork leaf leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point31 (valid_cons point90 (valid_cons point118 (valid_nil 2)))) equations2

private theorem point120 : ValidState 4 [] [leaf,leaf,(fork leaf (fork leaf leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point32 (valid_cons point88 (valid_cons point39 (valid_cons point116 (valid_cons point83 (valid_cons point119 (valid_nil 3))))))) equations3

private theorem point121 : ValidState 1 [] [(fork leaf (fork leaf (fork leaf (fork (fork leaf leaf) leaf))))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point122 : ValidState 2 [] [leaf,(fork leaf (fork leaf (fork (fork leaf leaf) leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point121 (valid_nil 1)) equations1

private theorem point123 : ValidState 3 [] [leaf,leaf,(fork leaf (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point34 (valid_cons point99 (valid_cons point122 (valid_nil 2)))) equations2

private theorem point124 : ValidState 4 [] [leaf,leaf,leaf,(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point35 (valid_cons point35 (valid_cons point60 (valid_cons point77 (valid_cons point102 (valid_cons point123 (valid_nil 3))))))) equations3

private theorem point125 : ValidState 5 [] [leaf,leaf,leaf,(fork leaf leaf),leaf] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point36 (valid_cons point36 (valid_cons point55 (valid_cons point40 (valid_cons point78 (valid_cons point97 (valid_cons point84 (valid_cons point120 (valid_cons point110 (valid_cons point124 (valid_nil 4))))))))))) equations13

private theorem point126 : ValidState 1 [] [(fork leaf (fork leaf (fork leaf (fork leaf (fork leaf leaf)))))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point127 : ValidState 2 [] [leaf,(fork leaf (fork leaf (fork leaf (fork leaf leaf))))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point126 (valid_nil 1)) equations1

private theorem point128 : ValidState 3 [] [leaf,leaf,(fork leaf (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point38 (valid_cons point113 (valid_cons point127 (valid_nil 2)))) equations2

private theorem point129 : ValidState 4 [] [leaf,leaf,leaf,(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point39 (valid_cons point39 (valid_cons point88 (valid_cons point83 (valid_cons point116 (valid_cons point128 (valid_nil 3))))))) equations3

private theorem point130 : ValidState 5 [] [leaf,leaf,leaf,leaf,(fork leaf leaf)] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point40 (valid_cons point40 (valid_cons point40 (valid_cons point55 (valid_cons point84 (valid_cons point84 (valid_cons point97 (valid_cons point110 (valid_cons point120 (valid_cons point129 (valid_nil 4))))))))))) equations14

private theorem point131 : ValidState 6 [] [leaf,leaf,leaf,leaf,leaf,leaf] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point41 (valid_cons point41 (valid_cons point41 (valid_cons point41 (valid_cons point41 (valid_cons point85 (valid_cons point85 (valid_cons point85 (valid_cons point85 (valid_cons point111 (valid_cons point111 (valid_cons point111 (valid_cons point125 (valid_cons point125 (valid_cons point130 (valid_nil 5)))))))))))))))) equations15

private theorem point132 : ValidState 2 [leaf] [(fork (fork (fork (fork leaf leaf) leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point133 : ValidState 3 [leaf] [(fork (fork (fork leaf leaf) leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point132 (valid_nil 2)) equations1

private theorem point134 : ValidState 2 [leaf] [(fork (fork (fork leaf leaf) leaf) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point135 : ValidState 3 [leaf] [(fork (fork leaf leaf) leaf),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point134 (valid_nil 2)) equations1

private theorem point136 : ValidState 4 [leaf] [(fork (fork leaf leaf) leaf),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point133 (valid_cons point133 (valid_cons point135 (valid_nil 3)))) equations2

private theorem point137 : ValidState 2 [leaf] [(fork (fork (fork leaf leaf) (fork leaf leaf)) leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations4

private theorem point138 : ValidState 3 [leaf] [(fork (fork leaf leaf) (fork leaf leaf)),leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point137 (valid_nil 2)) equations5

private theorem point139 : ValidState 2 [leaf] [(fork (fork leaf leaf) (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point140 : ValidState 3 [leaf] [(fork leaf leaf),(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point139 (valid_nil 2)) equations1

private theorem point141 : ValidState 4 [leaf] [(fork leaf leaf),(fork leaf leaf),leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point138 (valid_cons point135 (valid_cons point140 (valid_nil 3)))) equations16

private theorem point142 : ValidState 2 [leaf] [(fork (fork leaf leaf) (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point143 : ValidState 3 [leaf] [(fork leaf leaf),(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point142 (valid_nil 2)) equations1

private theorem point144 : ValidState 4 [leaf] [(fork leaf leaf),leaf,(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point135 (valid_cons point138 (valid_cons point143 (valid_nil 3)))) equations17

private theorem point145 : ValidState 5 [leaf] [(fork leaf leaf),leaf,leaf,leaf] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point136 (valid_cons point136 (valid_cons point136 (valid_cons point141 (valid_cons point141 (valid_cons point144 (valid_nil 4))))))) equations18

private theorem point146 : ValidState 2 [leaf] [(fork (fork (fork leaf (fork leaf leaf)) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point147 : ValidState 3 [leaf] [(fork (fork leaf (fork leaf leaf)) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point146 (valid_nil 2)) equations1

private theorem point148 : ValidState 2 [leaf] [(fork (fork leaf (fork leaf leaf)) (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point149 : ValidState 3 [leaf] [(fork leaf (fork leaf leaf)),(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point148 (valid_nil 2)) equations1

private theorem point150 : ValidState 4 [leaf] [(fork leaf (fork leaf leaf)),leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point147 (valid_cons point147 (valid_cons point149 (valid_nil 3)))) equations2

private theorem point151 : ValidState 2 [leaf] [(fork (fork leaf (fork (fork leaf leaf) leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point152 : ValidState 3 [leaf] [(fork leaf (fork (fork leaf leaf) leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point151 (valid_nil 2)) equations1

private theorem point153 : ValidState 2 [leaf] [(fork leaf (fork (fork (fork leaf leaf) leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point154 : ValidState 3 [leaf] [leaf,(fork (fork (fork leaf leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point153 (valid_nil 2)) equations1

private theorem point155 : ValidState 4 [leaf] [leaf,(fork (fork leaf leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point152 (valid_cons point140 (valid_cons point154 (valid_nil 3)))) equations2

private theorem point156 : ValidState 2 [leaf] [(fork leaf (fork (fork leaf leaf) (fork leaf leaf)))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations4

private theorem point157 : ValidState 3 [leaf] [leaf,(fork (fork leaf leaf) (fork leaf leaf))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point156 (valid_nil 2)) equations5

private theorem point158 : ValidState 4 [leaf] [leaf,(fork leaf leaf),(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point149 (valid_cons point149 (valid_cons point157 (valid_nil 3)))) equations19

private theorem point159 : ValidState 5 [leaf] [leaf,(fork leaf leaf),leaf,leaf] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point150 (valid_cons point141 (valid_cons point141 (valid_cons point155 (valid_cons point155 (valid_cons point158 (valid_nil 4))))))) equations20

private theorem point160 : ValidState 2 [leaf] [(fork (fork leaf (fork leaf (fork leaf leaf))) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point161 : ValidState 3 [leaf] [(fork leaf (fork leaf (fork leaf leaf))),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point160 (valid_nil 2)) equations1

private theorem point162 : ValidState 2 [leaf] [(fork leaf (fork (fork leaf (fork leaf leaf)) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point163 : ValidState 3 [leaf] [leaf,(fork (fork leaf (fork leaf leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point162 (valid_nil 2)) equations1

private theorem point164 : ValidState 4 [leaf] [leaf,(fork leaf (fork leaf leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point161 (valid_cons point143 (valid_cons point163 (valid_nil 3)))) equations2

private theorem point165 : ValidState 2 [leaf] [(fork leaf (fork leaf (fork (fork leaf leaf) leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point166 : ValidState 3 [leaf] [leaf,(fork leaf (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point165 (valid_nil 2)) equations1

private theorem point167 : ValidState 4 [leaf] [leaf,leaf,(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point140 (valid_cons point152 (valid_cons point166 (valid_nil 3)))) equations2

private theorem point168 : ValidState 5 [leaf] [leaf,leaf,(fork leaf leaf),leaf] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point141 (valid_cons point150 (valid_cons point144 (valid_cons point164 (valid_cons point158 (valid_cons point167 (valid_nil 4))))))) equations21

private theorem point169 : ValidState 2 [leaf] [(fork leaf (fork leaf (fork leaf (fork leaf leaf))))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point170 : ValidState 3 [leaf] [leaf,(fork leaf (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point169 (valid_nil 2)) equations1

private theorem point171 : ValidState 4 [leaf] [leaf,leaf,(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point143 (valid_cons point161 (valid_cons point170 (valid_nil 3)))) equations2

private theorem point172 : ValidState 5 [leaf] [leaf,leaf,leaf,(fork leaf leaf)] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point144 (valid_cons point144 (valid_cons point150 (valid_cons point158 (valid_cons point164 (valid_cons point171 (valid_nil 4))))))) equations22

private theorem point173 : ValidState 6 [leaf] [leaf,leaf,leaf,leaf,leaf] sample5 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point145 (valid_cons point145 (valid_cons point145 (valid_cons point145 (valid_cons point159 (valid_cons point159 (valid_cons point159 (valid_cons point168 (valid_cons point168 (valid_cons point172 (valid_nil 5))))))))))) equations23

private theorem point174 : ValidState 2 [(fork leaf leaf)] [(fork (fork (fork leaf leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point175 : ValidState 3 [(fork leaf leaf)] [(fork (fork leaf leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point174 (valid_nil 2)) equations1

private theorem point176 : ValidState 2 [(fork leaf leaf)] [(fork (fork leaf leaf) (fork leaf leaf))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations4

private theorem point177 : ValidState 3 [(fork leaf leaf)] [(fork leaf leaf),(fork leaf leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point176 (valid_nil 2)) equations5

private theorem point178 : ValidState 4 [(fork leaf leaf)] [(fork leaf leaf),leaf,leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point175 (valid_cons point175 (valid_cons point177 (valid_nil 3)))) equations19

private theorem point179 : ValidState 2 [(fork leaf leaf)] [(fork (fork leaf (fork leaf leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point180 : ValidState 3 [(fork leaf leaf)] [(fork leaf (fork leaf leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point179 (valid_nil 2)) equations1

private theorem point181 : ValidState 2 [(fork leaf leaf)] [(fork leaf (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point182 : ValidState 3 [(fork leaf leaf)] [leaf,(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point181 (valid_nil 2)) equations1

private theorem point183 : ValidState 4 [(fork leaf leaf)] [leaf,(fork leaf leaf),leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point180 (valid_cons point177 (valid_cons point182 (valid_nil 3)))) equations17

private theorem point184 : ValidState 2 [(fork leaf leaf)] [(fork leaf (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point185 : ValidState 3 [(fork leaf leaf)] [leaf,(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point184 (valid_nil 2)) equations1

private theorem point186 : ValidState 4 [(fork leaf leaf)] [leaf,leaf,(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point177 (valid_cons point180 (valid_cons point185 (valid_nil 3)))) equations16

private theorem point187 : ValidState 5 [(fork leaf leaf)] [leaf,leaf,leaf,leaf] sample6 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point178 (valid_cons point178 (valid_cons point178 (valid_cons point183 (valid_cons point183 (valid_cons point186 (valid_nil 4))))))) equations24

private theorem point188 : ValidState 3 [leaf,leaf] [(fork (fork (fork leaf leaf) leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point174 (valid_nil 2)) equations1

private theorem point189 : ValidState 4 [leaf,leaf] [(fork (fork leaf leaf) leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point175 (valid_cons point188 (valid_nil 3))) equations25

private theorem point190 : ValidState 3 [leaf,leaf] [(fork (fork leaf leaf) (fork leaf leaf))] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point176 (valid_nil 2)) equations5

private theorem point191 : ValidState 4 [leaf,leaf] [(fork leaf leaf),(fork leaf leaf)] sample7 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point177 (valid_cons point190 (valid_nil 3))) equations26

private theorem point192 : ValidState 5 [leaf,leaf] [(fork leaf leaf),leaf,leaf] sample8 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point178 (valid_cons point189 (valid_cons point189 (valid_cons point191 (valid_nil 4))))) equations27

private theorem point193 : ValidState 3 [leaf,leaf] [(fork (fork leaf (fork leaf leaf)) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point179 (valid_nil 2)) equations1

private theorem point194 : ValidState 4 [leaf,leaf] [(fork leaf (fork leaf leaf)),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point180 (valid_cons point193 (valid_nil 3))) equations25

private theorem point195 : ValidState 3 [leaf,leaf] [(fork leaf (fork (fork leaf leaf) leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point181 (valid_nil 2)) equations1

private theorem point196 : ValidState 4 [leaf,leaf] [leaf,(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point182 (valid_cons point195 (valid_nil 3))) equations25

private theorem point197 : ValidState 5 [leaf,leaf] [leaf,(fork leaf leaf),leaf] sample8 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point183 (valid_cons point194 (valid_cons point191 (valid_cons point196 (valid_nil 4))))) equations28

private theorem point198 : ValidState 3 [leaf,leaf] [(fork leaf (fork leaf (fork leaf leaf)))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point184 (valid_nil 2)) equations1

private theorem point199 : ValidState 4 [leaf,leaf] [leaf,(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point185 (valid_cons point198 (valid_nil 3))) equations25

private theorem point200 : ValidState 5 [leaf,leaf] [leaf,leaf,(fork leaf leaf)] sample8 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point186 (valid_cons point191 (valid_cons point194 (valid_cons point199 (valid_nil 4))))) equations29

private theorem point201 : ValidState 6 [leaf,leaf] [leaf,leaf,leaf,leaf] sample9 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point187 (valid_cons point192 (valid_cons point192 (valid_cons point192 (valid_cons point197 (valid_cons point197 (valid_cons point200 (valid_nil 5)))))))) equations30

private theorem point202 : ValidState 2 [(fork (fork leaf leaf) leaf)] [(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point203 : ValidState 3 [(fork (fork leaf leaf) leaf)] [(fork leaf leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point202 (valid_nil 2)) equations1

private theorem point204 : ValidState 2 [(fork (fork leaf leaf) leaf)] [(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point205 : ValidState 3 [(fork (fork leaf leaf) leaf)] [leaf,(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point204 (valid_nil 2)) equations1

private theorem point206 : ValidState 4 [(fork (fork leaf leaf) leaf)] [leaf,leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point203 (valid_cons point203 (valid_cons point205 (valid_nil 3)))) equations2

private theorem point207 : ValidState 3 [(fork leaf leaf),leaf] [(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point202 (valid_nil 2)) equations1

private theorem point208 : ValidState 4 [(fork leaf leaf),leaf] [(fork leaf leaf),leaf] sample10 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point203 (valid_cons point207 (valid_nil 3))) equations31

private theorem point209 : ValidState 3 [(fork leaf leaf),leaf] [(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point204 (valid_nil 2)) equations1

private theorem point210 : ValidState 4 [(fork leaf leaf),leaf] [leaf,(fork leaf leaf)] sample10 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point205 (valid_cons point209 (valid_nil 3))) equations31

private theorem point211 : ValidState 5 [(fork leaf leaf),leaf] [leaf,leaf,leaf] sample11 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point206 (valid_cons point208 (valid_cons point208 (valid_cons point210 (valid_nil 4))))) equations32

private theorem point212 : ValidState 2 [(fork leaf (fork leaf leaf))] [(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point213 : ValidState 3 [(fork leaf (fork leaf leaf))] [(fork leaf leaf),leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point212 (valid_nil 2)) equations1

private theorem point214 : ValidState 2 [(fork leaf (fork leaf leaf))] [(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point215 : ValidState 3 [(fork leaf (fork leaf leaf))] [leaf,(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point214 (valid_nil 2)) equations1

private theorem point216 : ValidState 4 [(fork leaf (fork leaf leaf))] [leaf,leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point213 (valid_cons point213 (valid_cons point215 (valid_nil 3)))) equations2

private theorem point217 : ValidState 3 [leaf,(fork leaf leaf)] [(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point212 (valid_nil 2)) equations1

private theorem point218 : ValidState 4 [leaf,(fork leaf leaf)] [(fork leaf leaf),leaf] sample10 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point213 (valid_cons point217 (valid_nil 3))) equations31

private theorem point219 : ValidState 3 [leaf,(fork leaf leaf)] [(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point214 (valid_nil 2)) equations1

private theorem point220 : ValidState 4 [leaf,(fork leaf leaf)] [leaf,(fork leaf leaf)] sample10 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point215 (valid_cons point219 (valid_nil 3))) equations31

private theorem point221 : ValidState 5 [leaf,(fork leaf leaf)] [leaf,leaf,leaf] sample11 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point216 (valid_cons point218 (valid_cons point218 (valid_cons point220 (valid_nil 4))))) equations32

private theorem point222 : ValidState 4 [leaf,leaf,leaf] [(fork (fork leaf leaf) leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point207 (valid_cons point207 (valid_cons point217 (valid_nil 3)))) equations2

private theorem point223 : ValidState 5 [leaf,leaf,leaf] [(fork leaf leaf),leaf] sample11 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point208 (valid_cons point208 (valid_cons point218 (valid_cons point222 (valid_nil 4))))) equations33

private theorem point224 : ValidState 4 [leaf,leaf,leaf] [(fork leaf (fork leaf leaf))] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point209 (valid_cons point209 (valid_cons point219 (valid_nil 3)))) equations2

private theorem point225 : ValidState 5 [leaf,leaf,leaf] [leaf,(fork leaf leaf)] sample11 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point210 (valid_cons point210 (valid_cons point220 (valid_cons point224 (valid_nil 4))))) equations33

private theorem point226 : ValidState 6 [leaf,leaf,leaf] [leaf,leaf,leaf] sample12 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point211 (valid_cons point211 (valid_cons point221 (valid_cons point223 (valid_cons point223 (valid_cons point225 (valid_nil 5))))))) equations34

private theorem point227 : ValidState 2 [(fork (fork (fork leaf leaf) leaf) leaf)] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point228 : ValidState 3 [(fork (fork (fork leaf leaf) leaf) leaf)] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point227 (valid_nil 2)) equations1

private theorem point229 : ValidState 3 [(fork (fork leaf leaf) leaf),leaf] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point227 (valid_nil 2)) equations1

private theorem point230 : ValidState 4 [(fork (fork leaf leaf) leaf),leaf] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point228 (valid_cons point229 (valid_nil 3))) equations25

private theorem point231 : ValidState 2 [(fork (fork leaf leaf) (fork leaf leaf))] [(fork leaf leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations4

private theorem point232 : ValidState 3 [(fork (fork leaf leaf) (fork leaf leaf))] [leaf,leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point231 (valid_nil 2)) equations5

private theorem point233 : ValidState 3 [(fork leaf leaf),(fork leaf leaf)] [(fork leaf leaf)] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point231 (valid_nil 2)) equations5

private theorem point234 : ValidState 4 [(fork leaf leaf),(fork leaf leaf)] [leaf,leaf] sample7 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point232 (valid_cons point233 (valid_nil 3))) equations26

private theorem point235 : ValidState 4 [(fork leaf leaf),leaf,leaf] [(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point229 (valid_cons point229 (valid_cons point233 (valid_nil 3)))) equations19

private theorem point236 : ValidState 5 [(fork leaf leaf),leaf,leaf] [leaf,leaf] sample8 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point230 (valid_cons point230 (valid_cons point234 (valid_cons point235 (valid_nil 4))))) equations35

private theorem point237 : ValidState 2 [(fork (fork leaf (fork leaf leaf)) leaf)] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point238 : ValidState 3 [(fork (fork leaf (fork leaf leaf)) leaf)] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point237 (valid_nil 2)) equations1

private theorem point239 : ValidState 3 [(fork leaf (fork leaf leaf)),leaf] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point237 (valid_nil 2)) equations1

private theorem point240 : ValidState 4 [(fork leaf (fork leaf leaf)),leaf] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point238 (valid_cons point239 (valid_nil 3))) equations25

private theorem point241 : ValidState 2 [(fork leaf (fork (fork leaf leaf) leaf))] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point242 : ValidState 3 [(fork leaf (fork (fork leaf leaf) leaf))] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point241 (valid_nil 2)) equations1

private theorem point243 : ValidState 3 [leaf,(fork (fork leaf leaf) leaf)] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point241 (valid_nil 2)) equations1

private theorem point244 : ValidState 4 [leaf,(fork (fork leaf leaf) leaf)] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point242 (valid_cons point243 (valid_nil 3))) equations25

private theorem point245 : ValidState 4 [leaf,(fork leaf leaf),leaf] [(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point239 (valid_cons point233 (valid_cons point243 (valid_nil 3)))) equations17

private theorem point246 : ValidState 5 [leaf,(fork leaf leaf),leaf] [leaf,leaf] sample8 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point240 (valid_cons point234 (valid_cons point244 (valid_cons point245 (valid_nil 4))))) equations36

private theorem point247 : ValidState 2 [(fork leaf (fork leaf (fork leaf leaf)))] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point248 : ValidState 3 [(fork leaf (fork leaf (fork leaf leaf)))] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point247 (valid_nil 2)) equations1

private theorem point249 : ValidState 3 [leaf,(fork leaf (fork leaf leaf))] [(fork leaf leaf)] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point247 (valid_nil 2)) equations1

private theorem point250 : ValidState 4 [leaf,(fork leaf (fork leaf leaf))] [leaf,leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point248 (valid_cons point249 (valid_nil 3))) equations25

private theorem point251 : ValidState 4 [leaf,leaf,(fork leaf leaf)] [(fork leaf leaf)] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point233 (valid_cons point239 (valid_cons point249 (valid_nil 3)))) equations16

private theorem point252 : ValidState 5 [leaf,leaf,(fork leaf leaf)] [leaf,leaf] sample8 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point234 (valid_cons point240 (valid_cons point250 (valid_cons point251 (valid_nil 4))))) equations37

private theorem point253 : ValidState 5 [leaf,leaf,leaf,leaf] [(fork leaf leaf)] sample6 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point235 (valid_cons point235 (valid_cons point235 (valid_cons point245 (valid_cons point245 (valid_cons point251 (valid_nil 4))))))) equations24

private theorem point254 : ValidState 6 [leaf,leaf,leaf,leaf] [leaf,leaf] sample9 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point236 (valid_cons point236 (valid_cons point236 (valid_cons point246 (valid_cons point246 (valid_cons point252 (valid_cons point253 (valid_nil 5)))))))) equations38

private theorem point255 : ValidState 2 [(fork (fork (fork (fork leaf leaf) leaf) leaf) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point256 : ValidState 3 [(fork (fork (fork leaf leaf) leaf) leaf),leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point255 (valid_nil 2)) equations1

private theorem point257 : ValidState 2 [(fork (fork (fork leaf leaf) leaf) (fork leaf leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point258 : ValidState 3 [(fork (fork leaf leaf) leaf),(fork leaf leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point257 (valid_nil 2)) equations1

private theorem point259 : ValidState 4 [(fork (fork leaf leaf) leaf),leaf,leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point256 (valid_cons point256 (valid_cons point258 (valid_nil 3)))) equations2

private theorem point260 : ValidState 2 [(fork (fork (fork leaf leaf) (fork leaf leaf)) leaf)] [leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations4

private theorem point261 : ValidState 3 [(fork (fork leaf leaf) (fork leaf leaf)),leaf] [leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point260 (valid_nil 2)) equations5

private theorem point262 : ValidState 2 [(fork (fork leaf leaf) (fork (fork leaf leaf) leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point263 : ValidState 3 [(fork leaf leaf),(fork (fork leaf leaf) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point262 (valid_nil 2)) equations1

private theorem point264 : ValidState 4 [(fork leaf leaf),(fork leaf leaf),leaf] [leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point261 (valid_cons point258 (valid_cons point263 (valid_nil 3)))) equations16

private theorem point265 : ValidState 2 [(fork (fork leaf leaf) (fork leaf (fork leaf leaf)))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point266 : ValidState 3 [(fork leaf leaf),(fork leaf (fork leaf leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point265 (valid_nil 2)) equations1

private theorem point267 : ValidState 4 [(fork leaf leaf),leaf,(fork leaf leaf)] [leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point258 (valid_cons point261 (valid_cons point266 (valid_nil 3)))) equations17

private theorem point268 : ValidState 5 [(fork leaf leaf),leaf,leaf,leaf] [leaf] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point259 (valid_cons point259 (valid_cons point259 (valid_cons point264 (valid_cons point264 (valid_cons point267 (valid_nil 4))))))) equations18

private theorem point269 : ValidState 2 [(fork (fork (fork leaf (fork leaf leaf)) leaf) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point270 : ValidState 3 [(fork (fork leaf (fork leaf leaf)) leaf),leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point269 (valid_nil 2)) equations1

private theorem point271 : ValidState 2 [(fork (fork leaf (fork leaf leaf)) (fork leaf leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point272 : ValidState 3 [(fork leaf (fork leaf leaf)),(fork leaf leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point271 (valid_nil 2)) equations1

private theorem point273 : ValidState 4 [(fork leaf (fork leaf leaf)),leaf,leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point270 (valid_cons point270 (valid_cons point272 (valid_nil 3)))) equations2

private theorem point274 : ValidState 2 [(fork (fork leaf (fork (fork leaf leaf) leaf)) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point275 : ValidState 3 [(fork leaf (fork (fork leaf leaf) leaf)),leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point274 (valid_nil 2)) equations1

private theorem point276 : ValidState 2 [(fork leaf (fork (fork (fork leaf leaf) leaf) leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point277 : ValidState 3 [leaf,(fork (fork (fork leaf leaf) leaf) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point276 (valid_nil 2)) equations1

private theorem point278 : ValidState 4 [leaf,(fork (fork leaf leaf) leaf),leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point275 (valid_cons point263 (valid_cons point277 (valid_nil 3)))) equations2

private theorem point279 : ValidState 2 [(fork leaf (fork (fork leaf leaf) (fork leaf leaf)))] [leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations4

private theorem point280 : ValidState 3 [leaf,(fork (fork leaf leaf) (fork leaf leaf))] [leaf] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point279 (valid_nil 2)) equations5

private theorem point281 : ValidState 4 [leaf,(fork leaf leaf),(fork leaf leaf)] [leaf] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point272 (valid_cons point272 (valid_cons point280 (valid_nil 3)))) equations19

private theorem point282 : ValidState 5 [leaf,(fork leaf leaf),leaf,leaf] [leaf] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point273 (valid_cons point264 (valid_cons point264 (valid_cons point278 (valid_cons point278 (valid_cons point281 (valid_nil 4))))))) equations20

private theorem point283 : ValidState 2 [(fork (fork leaf (fork leaf (fork leaf leaf))) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point284 : ValidState 3 [(fork leaf (fork leaf (fork leaf leaf))),leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point283 (valid_nil 2)) equations1

private theorem point285 : ValidState 2 [(fork leaf (fork (fork leaf (fork leaf leaf)) leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point286 : ValidState 3 [leaf,(fork (fork leaf (fork leaf leaf)) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point285 (valid_nil 2)) equations1

private theorem point287 : ValidState 4 [leaf,(fork leaf (fork leaf leaf)),leaf] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point284 (valid_cons point266 (valid_cons point286 (valid_nil 3)))) equations2

private theorem point288 : ValidState 2 [(fork leaf (fork leaf (fork (fork leaf leaf) leaf)))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point289 : ValidState 3 [leaf,(fork leaf (fork (fork leaf leaf) leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point288 (valid_nil 2)) equations1

private theorem point290 : ValidState 4 [leaf,leaf,(fork (fork leaf leaf) leaf)] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point263 (valid_cons point275 (valid_cons point289 (valid_nil 3)))) equations2

private theorem point291 : ValidState 5 [leaf,leaf,(fork leaf leaf),leaf] [leaf] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point264 (valid_cons point273 (valid_cons point267 (valid_cons point287 (valid_cons point281 (valid_cons point290 (valid_nil 4))))))) equations21

private theorem point292 : ValidState 2 [(fork leaf (fork leaf (fork leaf (fork leaf leaf))))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 1) equations0

private theorem point293 : ValidState 3 [leaf,(fork leaf (fork leaf (fork leaf leaf)))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point292 (valid_nil 2)) equations1

private theorem point294 : ValidState 4 [leaf,leaf,(fork leaf (fork leaf leaf))] [leaf] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point266 (valid_cons point284 (valid_cons point293 (valid_nil 3)))) equations2

private theorem point295 : ValidState 5 [leaf,leaf,leaf,(fork leaf leaf)] [leaf] sample4 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point267 (valid_cons point267 (valid_cons point273 (valid_cons point281 (valid_cons point287 (valid_cons point294 (valid_nil 4))))))) equations22

private theorem point296 : ValidState 6 [leaf,leaf,leaf,leaf,leaf] [leaf] sample5 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point268 (valid_cons point268 (valid_cons point268 (valid_cons point268 (valid_cons point282 (valid_cons point282 (valid_cons point282 (valid_cons point291 (valid_cons point291 (valid_cons point295 (valid_nil 5))))))))))) equations23

private theorem point297 : ValidState 1 [(fork (fork (fork (fork (fork leaf leaf) leaf) leaf) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point298 : ValidState 2 [(fork (fork (fork (fork leaf leaf) leaf) leaf) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point297 (valid_nil 1)) equations1

private theorem point299 : ValidState 1 [(fork (fork (fork (fork leaf leaf) leaf) leaf) (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point300 : ValidState 2 [(fork (fork (fork leaf leaf) leaf) leaf),(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point299 (valid_nil 1)) equations1

private theorem point301 : ValidState 3 [(fork (fork (fork leaf leaf) leaf) leaf),leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point298 (valid_cons point298 (valid_cons point300 (valid_nil 2)))) equations2

private theorem point302 : ValidState 1 [(fork (fork (fork (fork leaf leaf) leaf) (fork leaf leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point303 : ValidState 2 [(fork (fork (fork leaf leaf) leaf) (fork leaf leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point302 (valid_nil 1)) equations1

private theorem point304 : ValidState 1 [(fork (fork (fork leaf leaf) leaf) (fork (fork leaf leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point305 : ValidState 2 [(fork (fork leaf leaf) leaf),(fork (fork leaf leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point304 (valid_nil 1)) equations1

private theorem point306 : ValidState 3 [(fork (fork leaf leaf) leaf),(fork leaf leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point303 (valid_cons point300 (valid_cons point305 (valid_nil 2)))) equations2

private theorem point307 : ValidState 1 [(fork (fork (fork leaf leaf) leaf) (fork leaf (fork leaf leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point308 : ValidState 2 [(fork (fork leaf leaf) leaf),(fork leaf (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point307 (valid_nil 1)) equations1

private theorem point309 : ValidState 3 [(fork (fork leaf leaf) leaf),leaf,(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point300 (valid_cons point303 (valid_cons point308 (valid_nil 2)))) equations2

private theorem point310 : ValidState 4 [(fork (fork leaf leaf) leaf),leaf,leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point301 (valid_cons point301 (valid_cons point301 (valid_cons point306 (valid_cons point306 (valid_cons point309 (valid_nil 3))))))) equations3

private theorem point311 : ValidState 1 [(fork (fork (fork (fork leaf leaf) (fork leaf leaf)) leaf) leaf)] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point312 : ValidState 2 [(fork (fork (fork leaf leaf) (fork leaf leaf)) leaf),leaf] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point311 (valid_nil 1)) equations5

private theorem point313 : ValidState 1 [(fork (fork (fork leaf leaf) (fork leaf leaf)) (fork leaf leaf))] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point314 : ValidState 2 [(fork (fork leaf leaf) (fork leaf leaf)),(fork leaf leaf)] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point313 (valid_nil 1)) equations5

private theorem point315 : ValidState 3 [(fork (fork leaf leaf) (fork leaf leaf)),leaf,leaf] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point312 (valid_cons point312 (valid_cons point314 (valid_nil 2)))) equations6

private theorem point316 : ValidState 1 [(fork (fork (fork leaf leaf) (fork (fork leaf leaf) leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point317 : ValidState 2 [(fork (fork leaf leaf) (fork (fork leaf leaf) leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point316 (valid_nil 1)) equations1

private theorem point318 : ValidState 1 [(fork (fork leaf leaf) (fork (fork (fork leaf leaf) leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point319 : ValidState 2 [(fork leaf leaf),(fork (fork (fork leaf leaf) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point318 (valid_nil 1)) equations1

private theorem point320 : ValidState 3 [(fork leaf leaf),(fork (fork leaf leaf) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point317 (valid_cons point305 (valid_cons point319 (valid_nil 2)))) equations2

private theorem point321 : ValidState 1 [(fork (fork leaf leaf) (fork (fork leaf leaf) (fork leaf leaf)))] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point322 : ValidState 2 [(fork leaf leaf),(fork (fork leaf leaf) (fork leaf leaf))] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point321 (valid_nil 1)) equations5

private theorem point323 : ValidState 3 [(fork leaf leaf),(fork leaf leaf),(fork leaf leaf)] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point314 (valid_cons point314 (valid_cons point322 (valid_nil 2)))) equations6

private theorem point324 : ValidState 4 [(fork leaf leaf),(fork leaf leaf),leaf,leaf] [] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point315 (valid_cons point306 (valid_cons point306 (valid_cons point320 (valid_cons point320 (valid_cons point323 (valid_nil 3))))))) equations7

private theorem point325 : ValidState 1 [(fork (fork (fork leaf leaf) (fork leaf (fork leaf leaf))) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point326 : ValidState 2 [(fork (fork leaf leaf) (fork leaf (fork leaf leaf))),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point325 (valid_nil 1)) equations1

private theorem point327 : ValidState 1 [(fork (fork leaf leaf) (fork (fork leaf (fork leaf leaf)) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point328 : ValidState 2 [(fork leaf leaf),(fork (fork leaf (fork leaf leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point327 (valid_nil 1)) equations1

private theorem point329 : ValidState 3 [(fork leaf leaf),(fork leaf (fork leaf leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point326 (valid_cons point308 (valid_cons point328 (valid_nil 2)))) equations2

private theorem point330 : ValidState 1 [(fork (fork leaf leaf) (fork leaf (fork (fork leaf leaf) leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point331 : ValidState 2 [(fork leaf leaf),(fork leaf (fork (fork leaf leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point330 (valid_nil 1)) equations1

private theorem point332 : ValidState 3 [(fork leaf leaf),leaf,(fork (fork leaf leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point305 (valid_cons point317 (valid_cons point331 (valid_nil 2)))) equations2

private theorem point333 : ValidState 4 [(fork leaf leaf),leaf,(fork leaf leaf),leaf] [] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point306 (valid_cons point315 (valid_cons point309 (valid_cons point329 (valid_cons point323 (valid_cons point332 (valid_nil 3))))))) equations8

private theorem point334 : ValidState 1 [(fork (fork leaf leaf) (fork leaf (fork leaf (fork leaf leaf))))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point335 : ValidState 2 [(fork leaf leaf),(fork leaf (fork leaf (fork leaf leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point334 (valid_nil 1)) equations1

private theorem point336 : ValidState 3 [(fork leaf leaf),leaf,(fork leaf (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point308 (valid_cons point326 (valid_cons point335 (valid_nil 2)))) equations2

private theorem point337 : ValidState 4 [(fork leaf leaf),leaf,leaf,(fork leaf leaf)] [] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point309 (valid_cons point309 (valid_cons point315 (valid_cons point323 (valid_cons point329 (valid_cons point336 (valid_nil 3))))))) equations9

private theorem point338 : ValidState 5 [(fork leaf leaf),leaf,leaf,leaf,leaf] [] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point310 (valid_cons point310 (valid_cons point310 (valid_cons point310 (valid_cons point324 (valid_cons point324 (valid_cons point324 (valid_cons point333 (valid_cons point333 (valid_cons point337 (valid_nil 4))))))))))) equations10

private theorem point339 : ValidState 1 [(fork (fork (fork (fork leaf (fork leaf leaf)) leaf) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point340 : ValidState 2 [(fork (fork (fork leaf (fork leaf leaf)) leaf) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point339 (valid_nil 1)) equations1

private theorem point341 : ValidState 1 [(fork (fork (fork leaf (fork leaf leaf)) leaf) (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point342 : ValidState 2 [(fork (fork leaf (fork leaf leaf)) leaf),(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point341 (valid_nil 1)) equations1

private theorem point343 : ValidState 3 [(fork (fork leaf (fork leaf leaf)) leaf),leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point340 (valid_cons point340 (valid_cons point342 (valid_nil 2)))) equations2

private theorem point344 : ValidState 1 [(fork (fork (fork leaf (fork leaf leaf)) (fork leaf leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point345 : ValidState 2 [(fork (fork leaf (fork leaf leaf)) (fork leaf leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point344 (valid_nil 1)) equations1

private theorem point346 : ValidState 1 [(fork (fork leaf (fork leaf leaf)) (fork (fork leaf leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point347 : ValidState 2 [(fork leaf (fork leaf leaf)),(fork (fork leaf leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point346 (valid_nil 1)) equations1

private theorem point348 : ValidState 3 [(fork leaf (fork leaf leaf)),(fork leaf leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point345 (valid_cons point342 (valid_cons point347 (valid_nil 2)))) equations2

private theorem point349 : ValidState 1 [(fork (fork leaf (fork leaf leaf)) (fork leaf (fork leaf leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point350 : ValidState 2 [(fork leaf (fork leaf leaf)),(fork leaf (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point349 (valid_nil 1)) equations1

private theorem point351 : ValidState 3 [(fork leaf (fork leaf leaf)),leaf,(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point342 (valid_cons point345 (valid_cons point350 (valid_nil 2)))) equations2

private theorem point352 : ValidState 4 [(fork leaf (fork leaf leaf)),leaf,leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point343 (valid_cons point343 (valid_cons point343 (valid_cons point348 (valid_cons point348 (valid_cons point351 (valid_nil 3))))))) equations3

private theorem point353 : ValidState 1 [(fork (fork (fork leaf (fork (fork leaf leaf) leaf)) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point354 : ValidState 2 [(fork (fork leaf (fork (fork leaf leaf) leaf)) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point353 (valid_nil 1)) equations1

private theorem point355 : ValidState 1 [(fork (fork leaf (fork (fork leaf leaf) leaf)) (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point356 : ValidState 2 [(fork leaf (fork (fork leaf leaf) leaf)),(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point355 (valid_nil 1)) equations1

private theorem point357 : ValidState 3 [(fork leaf (fork (fork leaf leaf) leaf)),leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point354 (valid_cons point354 (valid_cons point356 (valid_nil 2)))) equations2

private theorem point358 : ValidState 1 [(fork (fork leaf (fork (fork (fork leaf leaf) leaf) leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point359 : ValidState 2 [(fork leaf (fork (fork (fork leaf leaf) leaf) leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point358 (valid_nil 1)) equations1

private theorem point360 : ValidState 1 [(fork leaf (fork (fork (fork (fork leaf leaf) leaf) leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point361 : ValidState 2 [leaf,(fork (fork (fork (fork leaf leaf) leaf) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point360 (valid_nil 1)) equations1

private theorem point362 : ValidState 3 [leaf,(fork (fork (fork leaf leaf) leaf) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point359 (valid_cons point319 (valid_cons point361 (valid_nil 2)))) equations2

private theorem point363 : ValidState 1 [(fork leaf (fork (fork (fork leaf leaf) leaf) (fork leaf leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point364 : ValidState 2 [leaf,(fork (fork (fork leaf leaf) leaf) (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point363 (valid_nil 1)) equations1

private theorem point365 : ValidState 3 [leaf,(fork (fork leaf leaf) leaf),(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point356 (valid_cons point347 (valid_cons point364 (valid_nil 2)))) equations2

private theorem point366 : ValidState 4 [leaf,(fork (fork leaf leaf) leaf),leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point357 (valid_cons point320 (valid_cons point320 (valid_cons point362 (valid_cons point362 (valid_cons point365 (valid_nil 3))))))) equations3

private theorem point367 : ValidState 1 [(fork (fork leaf (fork (fork leaf leaf) (fork leaf leaf))) leaf)] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point368 : ValidState 2 [(fork leaf (fork (fork leaf leaf) (fork leaf leaf))),leaf] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point367 (valid_nil 1)) equations5

private theorem point369 : ValidState 1 [(fork leaf (fork (fork (fork leaf leaf) (fork leaf leaf)) leaf))] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point370 : ValidState 2 [leaf,(fork (fork (fork leaf leaf) (fork leaf leaf)) leaf)] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point369 (valid_nil 1)) equations5

private theorem point371 : ValidState 3 [leaf,(fork (fork leaf leaf) (fork leaf leaf)),leaf] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point368 (valid_cons point322 (valid_cons point370 (valid_nil 2)))) equations6

private theorem point372 : ValidState 1 [(fork leaf (fork (fork leaf leaf) (fork (fork leaf leaf) leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point373 : ValidState 2 [leaf,(fork (fork leaf leaf) (fork (fork leaf leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point372 (valid_nil 1)) equations1

private theorem point374 : ValidState 3 [leaf,(fork leaf leaf),(fork (fork leaf leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point347 (valid_cons point356 (valid_cons point373 (valid_nil 2)))) equations2

private theorem point375 : ValidState 4 [leaf,(fork leaf leaf),(fork leaf leaf),leaf] [] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point348 (valid_cons point348 (valid_cons point323 (valid_cons point371 (valid_cons point365 (valid_cons point374 (valid_nil 3))))))) equations9

private theorem point376 : ValidState 1 [(fork (fork leaf (fork leaf (fork leaf leaf))) (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point377 : ValidState 2 [(fork leaf (fork leaf (fork leaf leaf))),(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point376 (valid_nil 1)) equations1

private theorem point378 : ValidState 1 [(fork leaf (fork (fork leaf leaf) (fork leaf (fork leaf leaf))))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point379 : ValidState 2 [leaf,(fork (fork leaf leaf) (fork leaf (fork leaf leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point378 (valid_nil 1)) equations1

private theorem point380 : ValidState 3 [leaf,(fork leaf leaf),(fork leaf (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point350 (valid_cons point377 (valid_cons point379 (valid_nil 2)))) equations2

private theorem point381 : ValidState 4 [leaf,(fork leaf leaf),leaf,(fork leaf leaf)] [] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point351 (valid_cons point323 (valid_cons point348 (valid_cons point365 (valid_cons point371 (valid_cons point380 (valid_nil 3))))))) equations8

private theorem point382 : ValidState 5 [leaf,(fork leaf leaf),leaf,leaf,leaf] [] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point352 (valid_cons point324 (valid_cons point324 (valid_cons point324 (valid_cons point366 (valid_cons point366 (valid_cons point366 (valid_cons point375 (valid_cons point375 (valid_cons point381 (valid_nil 4))))))))))) equations11

private theorem point383 : ValidState 1 [(fork (fork (fork leaf (fork leaf (fork leaf leaf))) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point384 : ValidState 2 [(fork (fork leaf (fork leaf (fork leaf leaf))) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point383 (valid_nil 1)) equations1

private theorem point385 : ValidState 3 [(fork leaf (fork leaf (fork leaf leaf))),leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point384 (valid_cons point384 (valid_cons point377 (valid_nil 2)))) equations2

private theorem point386 : ValidState 1 [(fork (fork leaf (fork (fork leaf (fork leaf leaf)) leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point387 : ValidState 2 [(fork leaf (fork (fork leaf (fork leaf leaf)) leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point386 (valid_nil 1)) equations1

private theorem point388 : ValidState 1 [(fork leaf (fork (fork (fork leaf (fork leaf leaf)) leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point389 : ValidState 2 [leaf,(fork (fork (fork leaf (fork leaf leaf)) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point388 (valid_nil 1)) equations1

private theorem point390 : ValidState 3 [leaf,(fork (fork leaf (fork leaf leaf)) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point387 (valid_cons point328 (valid_cons point389 (valid_nil 2)))) equations2

private theorem point391 : ValidState 1 [(fork leaf (fork (fork leaf (fork leaf leaf)) (fork leaf leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point392 : ValidState 2 [leaf,(fork (fork leaf (fork leaf leaf)) (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point391 (valid_nil 1)) equations1

private theorem point393 : ValidState 3 [leaf,(fork leaf (fork leaf leaf)),(fork leaf leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point377 (valid_cons point350 (valid_cons point392 (valid_nil 2)))) equations2

private theorem point394 : ValidState 4 [leaf,(fork leaf (fork leaf leaf)),leaf,leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point385 (valid_cons point329 (valid_cons point329 (valid_cons point390 (valid_cons point390 (valid_cons point393 (valid_nil 3))))))) equations3

private theorem point395 : ValidState 1 [(fork (fork leaf (fork leaf (fork (fork leaf leaf) leaf))) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point396 : ValidState 2 [(fork leaf (fork leaf (fork (fork leaf leaf) leaf))),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point395 (valid_nil 1)) equations1

private theorem point397 : ValidState 1 [(fork leaf (fork (fork leaf (fork (fork leaf leaf) leaf)) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point398 : ValidState 2 [leaf,(fork (fork leaf (fork (fork leaf leaf) leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point397 (valid_nil 1)) equations1

private theorem point399 : ValidState 3 [leaf,(fork leaf (fork (fork leaf leaf) leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point396 (valid_cons point331 (valid_cons point398 (valid_nil 2)))) equations2

private theorem point400 : ValidState 1 [(fork leaf (fork leaf (fork (fork (fork leaf leaf) leaf) leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point401 : ValidState 2 [leaf,(fork leaf (fork (fork (fork leaf leaf) leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point400 (valid_nil 1)) equations1

private theorem point402 : ValidState 3 [leaf,leaf,(fork (fork (fork leaf leaf) leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point319 (valid_cons point359 (valid_cons point401 (valid_nil 2)))) equations2

private theorem point403 : ValidState 4 [leaf,leaf,(fork (fork leaf leaf) leaf),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point320 (valid_cons point357 (valid_cons point332 (valid_cons point399 (valid_cons point374 (valid_cons point402 (valid_nil 3))))))) equations3

private theorem point404 : ValidState 1 [(fork leaf (fork leaf (fork (fork leaf leaf) (fork leaf leaf))))] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations4

private theorem point405 : ValidState 2 [leaf,(fork leaf (fork (fork leaf leaf) (fork leaf leaf)))] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point404 (valid_nil 1)) equations5

private theorem point406 : ValidState 3 [leaf,leaf,(fork (fork leaf leaf) (fork leaf leaf))] [] sample1 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point322 (valid_cons point368 (valid_cons point405 (valid_nil 2)))) equations6

private theorem point407 : ValidState 4 [leaf,leaf,(fork leaf leaf),(fork leaf leaf)] [] sample2 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point323 (valid_cons point351 (valid_cons point351 (valid_cons point393 (valid_cons point393 (valid_cons point406 (valid_nil 3))))))) equations7

private theorem point408 : ValidState 5 [leaf,leaf,(fork leaf leaf),leaf,leaf] [] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point324 (valid_cons point352 (valid_cons point333 (valid_cons point333 (valid_cons point394 (valid_cons point375 (valid_cons point375 (valid_cons point403 (valid_cons point403 (valid_cons point407 (valid_nil 4))))))))))) equations12

private theorem point409 : ValidState 1 [(fork (fork leaf (fork leaf (fork leaf (fork leaf leaf)))) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point410 : ValidState 2 [(fork leaf (fork leaf (fork leaf (fork leaf leaf)))),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point409 (valid_nil 1)) equations1

private theorem point411 : ValidState 1 [(fork leaf (fork (fork leaf (fork leaf (fork leaf leaf))) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point412 : ValidState 2 [leaf,(fork (fork leaf (fork leaf (fork leaf leaf))) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point411 (valid_nil 1)) equations1

private theorem point413 : ValidState 3 [leaf,(fork leaf (fork leaf (fork leaf leaf))),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point410 (valid_cons point335 (valid_cons point412 (valid_nil 2)))) equations2

private theorem point414 : ValidState 1 [(fork leaf (fork leaf (fork (fork leaf (fork leaf leaf)) leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point415 : ValidState 2 [leaf,(fork leaf (fork (fork leaf (fork leaf leaf)) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point414 (valid_nil 1)) equations1

private theorem point416 : ValidState 3 [leaf,leaf,(fork (fork leaf (fork leaf leaf)) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point328 (valid_cons point387 (valid_cons point415 (valid_nil 2)))) equations2

private theorem point417 : ValidState 4 [leaf,leaf,(fork leaf (fork leaf leaf)),leaf] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point329 (valid_cons point385 (valid_cons point336 (valid_cons point413 (valid_cons point380 (valid_cons point416 (valid_nil 3))))))) equations3

private theorem point418 : ValidState 1 [(fork leaf (fork leaf (fork leaf (fork (fork leaf leaf) leaf))))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point419 : ValidState 2 [leaf,(fork leaf (fork leaf (fork (fork leaf leaf) leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point418 (valid_nil 1)) equations1

private theorem point420 : ValidState 3 [leaf,leaf,(fork leaf (fork (fork leaf leaf) leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point331 (valid_cons point396 (valid_cons point419 (valid_nil 2)))) equations2

private theorem point421 : ValidState 4 [leaf,leaf,leaf,(fork (fork leaf leaf) leaf)] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point332 (valid_cons point332 (valid_cons point357 (valid_cons point374 (valid_cons point399 (valid_cons point420 (valid_nil 3))))))) equations3

private theorem point422 : ValidState 5 [leaf,leaf,leaf,(fork leaf leaf),leaf] [] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point333 (valid_cons point333 (valid_cons point352 (valid_cons point337 (valid_cons point375 (valid_cons point394 (valid_cons point381 (valid_cons point417 (valid_cons point407 (valid_cons point421 (valid_nil 4))))))))))) equations13

private theorem point423 : ValidState 1 [(fork leaf (fork leaf (fork leaf (fork leaf (fork leaf leaf)))))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_nil 0) equations0

private theorem point424 : ValidState 2 [leaf,(fork leaf (fork leaf (fork leaf (fork leaf leaf))))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point423 (valid_nil 1)) equations1

private theorem point425 : ValidState 3 [leaf,leaf,(fork leaf (fork leaf (fork leaf leaf)))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point335 (valid_cons point410 (valid_cons point424 (valid_nil 2)))) equations2

private theorem point426 : ValidState 4 [leaf,leaf,leaf,(fork leaf (fork leaf leaf))] [] sample0 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point336 (valid_cons point336 (valid_cons point385 (valid_cons point380 (valid_cons point413 (valid_cons point425 (valid_nil 3))))))) equations3

private theorem point427 : ValidState 5 [leaf,leaf,leaf,leaf,(fork leaf leaf)] [] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point337 (valid_cons point337 (valid_cons point337 (valid_cons point352 (valid_cons point381 (valid_cons point381 (valid_cons point394 (valid_cons point407 (valid_cons point417 (valid_cons point426 (valid_nil 4))))))))))) equations14

private theorem point428 : ValidState 6 [leaf,leaf,leaf,leaf,leaf,leaf] [] sample3 :=
  valid_step rfl (by decide +kernel)
    (valid_cons point338 (valid_cons point338 (valid_cons point338 (valid_cons point338 (valid_cons point338 (valid_cons point382 (valid_cons point382 (valid_cons point382 (valid_cons point382 (valid_cons point408 (valid_cons point408 (valid_cons point408 (valid_cons point422 (valid_cons point422 (valid_cons point427 (valid_nil 5)))))))))))))))) equations15

private def splitSample : ℕ → Coeff
  | 0 => sample3
  | 1 => sample5
  | 2 => sample9
  | 3 => sample12
  | 4 => sample9
  | 5 => sample5
  | 6 => sample3
  | _ => 0

private theorem split_sample_valid (k : Fin 7) :
    ValidState 6 (demeInitial k.val) (demeInitial (6-k.val)) (splitSample k.val) := by
  fin_cases k
  · exact point131
  · exact point173
  · exact point201
  · exact point226
  · exact point254
  · exact point296
  · exact point428

/-- Exact coefficient and reachable-state backward-equation certificates. -/
theorem two_deme_certificates :
    ∀ k : Fin 7, duringCheck 6 (demeInitial k.val) (demeInitial (6-k.val)) = true := by
  exact fun k => (split_sample_valid k).2

theorem two_deme_coefficients : demeCoefficients = explicitDemeCoefficients := by
  funext i
  unfold demeCoefficients
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [(split_sample_valid _).1]
  fin_cases i <;> decide +kernel

theorem two_deme_polynomial (x : ℚ) : evalCoeff demeCoefficients x = balancedMass x := by
  rw [two_deme_coefficients]
  norm_num [evalCoeff, explicitDemeCoefficients, balancedMass, Fin.sum_univ_succ]
  <;> ring

theorem balanced_mass_gap (x : ℚ) :
    1/5-balancedMass x = (1-x^2)^3*(2-9*x^2-3*x^4)/320 := by
  unfold balancedMass
  ring

theorem finite_time_witness :
    balancedMass (1/3) = 3895/19683 ∧
    1/5-balancedMass (1/3) = 208/98415 ∧
    demeCorrelation (1/3) = 23578/98415 ∧
    0 < demeCorrelation (1/3) ∧ demeCorrelation (1/3) < 6/25 := by
  norm_num [balancedMass, demeCorrelation]

theorem exchangeable_shape_mixture (b : ℚ) :
    (fun i j => b*balancedJoint i j + (1-b)*caterpillarJoint i j) =
      correlationJoint ((1+b)/5) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [balancedJoint, caterpillarJoint, correlationJoint]
  all_goals ring

theorem star_correlation_joint : correlationJoint (6/25) = joint2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [correlationJoint, joint2]

theorem correlation_eigenvectors (r : ℚ) :
    applyTable (crossCov (correlationJoint r)) contrast1 = (fun i => (r/3)*contrast1 i) ∧
    applyTable (crossCov (correlationJoint r)) contrast2 = (fun _ => 0) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, crossCov, correlationJoint, contrast1, contrast2, Fin.sum_univ_succ]
  all_goals ring

/-- Constant-category events after three loci require the same one-locus cell
    three times. This identity holds for every joint law, not only our model. -/
theorem three_locus_joint_general (j : Table) :
    outlierJoint 3 j constantRule3 = ∑ i, ∑ k, (j i k)^3 := by
  simp [outlierJoint, pairWalk, indicator, constantRule3, zeroCounts, inc,
    Fin.sum_univ_succ]
  <;> ring

theorem three_locus_joint_correlation (r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 = (r^3+6*r^2+2)/162 := by
  rw [three_locus_joint_general]
  norm_num [correlationJoint, Fin.sum_univ_succ]
  <;> ring

theorem three_locus_joint_gap (s r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 -
      outlierJoint 3 (correlationJoint s) constantRule3 =
      (r-s)*(r^2+r*s+s^2+6*(r+s))/162 := by
  rw [three_locus_joint_correlation, three_locus_joint_correlation]
  ring

/-- Exact difference between the actual covariance-row formulas. In the
    six-leaf model the common marginal and overlap-three law agree. -/
theorem finite_outlier_variance_gap :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) -
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) = 2457763055567872/2444957193623956875 := by
  rw [three_locus_pair2, three_locus_joint_correlation]
  norm_num [starVariance, varianceNumerator, demeCorrelation, balancedMass]

theorem finite_outlier_variance_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  have h := finite_outlier_variance_gap
  linarith

theorem finite_outlier_biased_second_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) + 605/513 <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) + 605/513 := by
  have h := finite_outlier_variance_strict
  linarith

theorem published_g_variance_gap :
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 joint2 (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) -
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) =
        2457763055567872/2444957193623956875 := by
  simp only [published_g_three_locus_mean, published_g_three_locus_joint, three_locus_pair3]
  exact finite_outlier_variance_gap

theorem six_leaf_gene_codes : geneCodes.length = 105 := by
  rw [gene_codes_eq]
  decide +kernel

theorem six_leaf_gene_codes_nodup : geneCodes.Nodup := by
  rw [gene_codes_eq]
  decide +kernel

theorem star_gene_weight_total : (geneCodes.map (geneWeight 3 2)).sum = 225 := by
  rw [gene_codes_eq]
  decide +kernel

theorem deme_gene_weight_total : (geneCodes.map (geneWeight 11685 7894)).sum = 885735 := by
  rw [gene_codes_eq]
  decide +kernel

private def total {α : Type} (xs : List α) (f : α → ℕ) := (xs.map f).sum

private theorem total_add {α : Type} (xs : List α) (f g : α → ℕ) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  simp only [total, List.sum_map_add]

private theorem total_mul {α : Type} (xs : List α) (f : α → ℕ) (a : ℕ) :
    total xs (fun x => a * f x) = a * total xs f := by
  simp only [total, List.sum_map_mul_left]

private theorem total_mul' {α : Type} (xs : List α) (f : α → ℕ) (a : ℕ) :
    total xs (fun x => f x * a) = total xs f * a := by
  simp only [total, List.sum_map_mul_right]

private theorem total_flat {α β : Type} (xs : List α) (ys : α → List β) (f : β → ℕ) :
    total (xs.flatMap ys) f = total xs (fun i => total (ys i) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at *
    rw [ih]

private theorem total_congr {α : Type} {xs : List α} (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  unfold total
  exact congrArg List.sum (List.map_congr_left h)

private def triple (w : GeneCode → ℕ) (f : GeneCode → GeneCode → GeneCode → ℕ) :=
  total geneCodes fun a => total geneCodes fun b => total geneCodes fun c =>
    w a * w b * w c * f a b c

private theorem triple_congr (w : GeneCode → ℕ) (f g : GeneCode → GeneCode → GeneCode → ℕ)
    (h : ∀ a ∈ geneCodes, ∀ b c, f a b c = g a b c) : triple w f = triple w g := by
  apply total_congr
  intro a ha
  simp only [h a ha]

private theorem triple_add (w : GeneCode → ℕ) (f g : GeneCode → GeneCode → GeneCode → ℕ) :
    triple w (fun a b c => f a b c + g a b c) = triple w f + triple w g := by
  simp only [triple, Nat.mul_add, total_add]

private theorem triple_mul (w : GeneCode → ℕ) (f : GeneCode → GeneCode → GeneCode → ℕ)
    (n : ℕ) : triple w (fun a b c => n * f a b c) = n * triple w f := by
  unfold triple
  simp_rw [mul_left_comm (w _ * w _ * w _) n, total_mul]

private theorem triple_product (w f : GeneCode → ℕ) :
    triple w (fun a b c => f a * f b * f c) = (total geneCodes (fun a => w a * f a))^3 := by
  have h (a b c : GeneCode) :
      w a * w b * w c * (f a * f b * f c) = w a * f a * (w b * f b) * (w c * f c) := by ring
  simp only [triple, h, total_mul, total_mul']
  ring

private theorem triple_constant (w : GeneCode → ℕ) (n : ℕ) :
    triple w (fun _ _ _ => n) = (total geneCodes w)^3 * n := by
  simp only [triple, total_mul', total_mul]
  ring

private def agreement {α : Type} (xs : List α) (f : α → GeneCode → ℕ) (a b c : GeneCode) :=
  total xs fun i => f i a * f i b * f i c

private def momentSum {α : Type} (xs : List α) (f : α → GeneCode → ℕ) (w : GeneCode → ℕ) :=
  total xs fun i => (total geneCodes (fun a => w a * f i a))^3

/-- A common feature contributes the cube of its weighted incidence.
For the second moment the features are ordered pairs of categories. -/
private theorem triple_agreement {α : Type} (xs : List α) (f : α → GeneCode → ℕ)
    (w : GeneCode → ℕ) : triple w (agreement xs f) = momentSum xs f w := by
  induction xs with
  | nil => simp [agreement, total, triple, momentSum]
  | cons i xs ih =>
    have h : agreement (i::xs) f =
        fun a b c => f i a * f i b * f i c + agreement xs f a b c := by
      funext a b c
      simp [agreement, total]
    rw [h, triple_add, ih, triple_product]
    simp [momentSum, total]

private def pairList {α : Type} (xs : List α) := xs.flatMap (fun i => xs.map (Prod.mk i))

private def pairIndicator {α : Type} (f : α → GeneCode → ℕ) (p : α × α) (a : GeneCode) :=
  f p.1 a * f p.2 a

private theorem agreement_square {α : Type} (xs : List α) (f : α → GeneCode → ℕ) (a b c : GeneCode) :
    agreement (pairList xs) (pairIndicator f) a b c = (agreement xs f a b c)^2 := by
  unfold agreement pairList
  rw [total_flat, pow_two, ← total_mul']
  apply total_congr
  intro i _
  rw [← total_mul]
  unfold total
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, pairIndicator]
  ring

private def bit (x : Bool) : ℕ := if x then 1 else 0

private theorem bit_and (x y : Bool) : bit (x && y) = bit x * bit y := by
  cases x <;> cases y <;> decide

private theorem bits_sum (k n : ℕ) :
    countBits k n = total (List.range k) (fun i => bit (n.testBit i)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [countBits, ih, List.range_succ_eq_map]
    have hzero : bit (n.testBit 0) = n % 2 := by
      simp only [bit, Nat.testBit_zero, decide_eq_true_eq]
      split <;> omega
    simp only [total, List.map_cons, List.map_map, List.sum_cons,
      Function.comp_def, hzero, Nat.testBit_succ]

private def exactOne (a : GeneCode) (i : ℕ) :=
  bit (a.mask0.testBit i) + bit (a.mask1.testBit i) + bit (a.mask2.testBit i) = 1

private theorem genes_exclusive (a : GeneCode) (ha : a ∈ geneCodes) (i : ℕ) (hi : i < 15) :
    exactOne a i := by
  have h : ∀ g ∈ geneCodes, ∀ j : Fin 15, exactOne g j.val := by
    rw [gene_codes_eq]
    unfold exactOne
    decide +kernel
  exact h a ha ⟨i,hi⟩

private def categories := (List.range 15).flatMap (fun i => [(i,0), (i,1), (i,2)])

private def category (p : ℕ × ℕ) (g : GeneCode) : ℕ :=
  bit ((if p.2 = 0 then g.mask0 else if p.2 = 1 then g.mask1 else g.mask2).testBit p.1)

private theorem outlier_agreement (a : GeneCode) (ha : a ∈ geneCodes) (b c : GeneCode) :
    outlierCount3 a b c = agreement categories category a b c := by
  unfold outlierCount3 agreement categories
  rw [bits_sum, total_flat]
  apply total_congr
  intro i hi
  have one := genes_exclusive a ha i (List.mem_range.mp hi)
  change bit (((a.mask0 &&& (b.mask0 &&& c.mask0)) |||
    ((a.mask1 &&& (b.mask1 &&& c.mask1)) ||| (a.mask2 &&& (b.mask2 &&& c.mask2)))).testBit i) = _
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases h0 : a.mask0.testBit i <;> cases h1 : a.mask1.testBit i <;>
    cases h2 : a.mask2.testBit i <;>
    simp [exactOne, h0, h1, h2, total, category, bit_and, show bit true = 1 from rfl,
      show bit false = 0 from rfl] at one ⊢

private theorem square_identity (s : ℕ) :
    squareScore s + 600 * s = 400 * s^2 + 225 := by
  unfold squareScore
  split
  · subst s
    decide
  · have h : 15 ≤ 20*s := by omega
    have he : 20*s - 15 + 15 = 20*s := Nat.sub_add_cancel h
    nlinarith [congrArg (fun r : ℕ => r^2) he]

private theorem first_formula (x y : ℕ) :
    fullFirstNumerator x y = momentSum categories category (geneWeight x y) := by
  rw [← triple_agreement]
  exact triple_congr _ _ _ outlier_agreement

private theorem second_formula (x y : ℕ) :
    fullSecondNumerator x y + 600 * fullFirstNumerator x y =
      400 * momentSum (pairList categories) (pairIndicator category) (geneWeight x y) +
      (geneCodes.map (geneWeight x y)).sum^3 * 225 := by
  let w := geneWeight x y
  change triple w (fun a b c => squareScore (outlierCount3 a b c)) +
    600 * triple w outlierCount3 = 400 * momentSum _ _ w + (total geneCodes w)^3 * 225
  rw [← triple_agreement, ← triple_constant, ← triple_mul, ← triple_mul,
    ← triple_add, ← triple_add]
  apply triple_congr
  intro a ha b c
  rw [square_identity, outlier_agreement a ha, agreement_square]

private def blockCategories (i : ℕ) :=
  ((categories.drop i).take 9).flatMap (fun j => categories.map (Prod.mk j))

private theorem quadratic_sum (w : GeneCode → ℕ) :
    momentSum (pairList categories) (pairIndicator category) w =
      momentSum (blockCategories 0) (pairIndicator category) w +
      momentSum (blockCategories 9) (pairIndicator category) w +
      momentSum (blockCategories 18) (pairIndicator category) w +
      momentSum (blockCategories 27) (pairIndicator category) w +
      momentSum (blockCategories 36) (pairIndicator category) w := by
  have h : pairList categories = blockCategories 0 ++ blockCategories 9 ++
      blockCategories 18 ++ blockCategories 27 ++ blockCategories 36 := by decide +kernel
  rw [h]
  simp only [momentSum, total, List.map_append, List.sum_append]

private theorem star_linear :
    momentSum categories category (geneWeight 3 2) = 18984375 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem star_row_0 :
    momentSum (blockCategories 0) (pairIndicator category) (geneWeight 3 2) =
      13830021 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem star_row_9 :
    momentSum (blockCategories 9) (pairIndicator category) (geneWeight 3 2) =
      13830021 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem star_row_18 :
    momentSum (blockCategories 18) (pairIndicator category) (geneWeight 3 2) =
      13830021 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem star_row_27 :
    momentSum (blockCategories 27) (pairIndicator category) (geneWeight 3 2) =
      13830021 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem star_row_36 :
    momentSum (blockCategories 36) (pairIndicator category) (geneWeight 3 2) =
      13830021 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem star_quadratic :
    momentSum (pairList categories) (pairIndicator category) (geneWeight 3 2) = 69150105 := by
  rw [quadratic_sum, star_row_0, star_row_9, star_row_18, star_row_27, star_row_36]

private theorem deme_linear :
    momentSum categories category (geneWeight 11685 7894) = 1158137618032400625 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem deme_row_0 :
    momentSum (blockCategories 0) (pairIndicator category) (geneWeight 11685 7894) =
      843597847435588659 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem deme_row_9 :
    momentSum (blockCategories 9) (pairIndicator category) (geneWeight 11685 7894) =
      843597847435588659 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem deme_row_18 :
    momentSum (blockCategories 18) (pairIndicator category) (geneWeight 11685 7894) =
      843597847435588659 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem deme_row_27 :
    momentSum (blockCategories 27) (pairIndicator category) (geneWeight 11685 7894) =
      843597847435588659 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem deme_row_36 :
    momentSum (blockCategories 36) (pairIndicator category) (geneWeight 11685 7894) =
      843597847435588659 := by
  unfold momentSum
  rw [gene_codes_eq]
  decide +kernel

private theorem deme_quadratic :
    momentSum (pairList categories) (pairIndicator category) (geneWeight 11685 7894) = 4217989237177943295 := by
  rw [quadratic_sum, deme_row_0, deme_row_9, deme_row_18, deme_row_27, deme_row_36]

theorem star_full_second_numerator : fullSecondNumerator 3 2 = 18832307625 := by
  have h := second_formula 3 2
  rw [first_formula, star_linear, star_quadratic, star_gene_weight_total] at h
  exact Nat.add_right_cancel (m := 600 * 18984375) h

theorem deme_full_second_numerator :
    fullSecondNumerator 11685 7894 = 1148661702486111027375 := by
  have h := second_formula 11685 7894
  rw [first_formula, deme_linear, deme_quadratic, deme_gene_weight_total] at h
  exact Nat.add_right_cancel (m := 600 * 1158137618032400625) h

/-- Actual source-centred second moments on the explicit whole-gene-tree laws. -/
theorem actual_second_moment_gap :
    actualSecondMoment 3 2 - actualSecondMoment 11685 7894 =
      2457763055567872/2444957193623956875 := by
  unfold actualSecondMoment
  rw [star_full_second_numerator, deme_full_second_numerator]
  norm_num

theorem actual_second_moment_strict :
    actualSecondMoment 11685 7894 < actualSecondMoment 3 2 := by
  have h := actual_second_moment_gap
  linarith

/-- All-n covariance-row consequence; sampling consistency is the stated
    background bridge from this identity to the n-leaf donor-fan process. -/
theorem all_taxa_gap_scaling (n : ℕ) (α p b2 b2' b3 : ℚ) :
    starVariance n α p b2 b3 - starVariance n α p b2' b3 =
      (((n:ℚ)-4)*((n:ℚ)-5)/2) *
        (starVariance 6 α p b2 b3 - starVariance 6 α p b2' b3) := by
  unfold starVariance varianceNumerator
  norm_num
  ring

theorem star_full_first_numerator : fullFirstNumerator 3 2 = 18984375 := by
  rw [first_formula, star_linear]

theorem deme_full_first_numerator :
    fullFirstNumerator 11685 7894 = 1158137618032400625 := by
  rw [first_formula, deme_linear]

theorem actual_means_agree : actualMean 3 2 = 5/3 ∧ actualMean 11685 7894 = 5/3 := by
  unfold actualMean
  rw [star_full_first_numerator, deme_full_first_numerator]
  norm_num

theorem actual_variance_gap :
    actualVariance 3 2 - actualVariance 11685 7894 =
      2457763055567872/2444957193623956875 := by
  have h1 := actual_means_agree.1
  have h2 := actual_means_agree.2
  unfold actualVariance
  rw [h1,h2]
  have h := actual_second_moment_gap
  linarith

theorem actual_variance_strict : actualVariance 11685 7894 < actualVariance 3 2 := by
  have h := actual_variance_gap
  linarith

theorem all_taxa_table_variance_strict (n : ℕ) (hn : 6 ≤ n) :
    starVariance n (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3) (29/1125) <
    starVariance n (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  have hnq : (6:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
  have hfac : 0 < (((n:ℚ)-4)*((n:ℚ)-5)/2) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hgap := all_taxa_gap_scaling n (1/20) (1/9)
    (outlierJoint 3 joint2 constantRule3)
    (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3) (29/1125)
  rw [finite_outlier_variance_gap] at hgap
  have hp : 0 < (((n:ℚ)-4)*((n:ℚ)-5)/2) *
      (2457763055567872/2444957193623956875 : ℚ) := mul_pos hfac (by norm_num)
  linarith

/-!
Conditional analytic certificate for the paper's Gaussian bridge.

Klaassen and Wellner (1997), Section 6, equations (6.84), (6.88), and
(6.93), give the Hermite normalization and covariance expansion:
https://sites.stat.washington.edu/jaw/JAW-papers/jaw-klaassen-97Berntxt.pdf

The Gaussian-to-Hermite identification is an explicit `HasSum` assumption below;
it is not an axiom, and no covariance monotonicity is assumed. For a radial tail
at threshold c, the analytic coefficient calculation is
  E[1_{X^2+Y^2>c} (X^2-1)] = (c/2) exp(-c/2).
That calculation is likewise displayed as a coefficient hypothesis in the final
certificate, rather than claimed as a formalized Gaussian integral.
-/

theorem hermiteTerm_nonneg (a : ℕ → ℝ) (rho : ℝ) (hrho : 0 ≤ rho) (k : ℕ) :
    0 ≤ hermiteTerm a rho k := by
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg hrho _)

theorem hermiteTerm_mono (a : ℕ → ℝ) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (k : ℕ) :
    hermiteTerm a s k ≤ hermiteTerm a r k := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr _)
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem hermiteTerm_zero (a : ℕ → ℝ) (rho : ℝ) :
    hermiteTerm a rho 0 = (a 0) ^ 2 / 2 * rho ^ 2 := by
  norm_num [hermiteTerm]

/-- The degree-two term gives an explicit lower bound for the covariance gap.
    Both convergent series representations are visible hypotheses. -/
theorem hermite_series_gap (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs := by
  have hdiff : HasSum (fun k => hermiteTerm a r k - hermiteTerm a s k)
      (Cr - Cs) := hR.sub hS
  calc
    (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) =
        hermiteTerm a r 0 - hermiteTerm a s 0 := by
      rw [hermiteTerm_zero, hermiteTerm_zero]
      ring
    _ ≤ Cr - Cs := le_hasSum hdiff 0
      (fun k _ => sub_nonneg.mpr (hermiteTerm_mono a hs hsr k))

/-- A nonzero positive degree-two coefficient makes the comparison strict. -/
theorem hermite_series_strict (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (ha : 0 < a 0)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) : Cs < Cr := by
  have hsq : s ^ 2 < r ^ 2 := pow_lt_pow_left₀ hsr hs (by norm_num)
  have hlead : 0 < (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) :=
    mul_pos (div_pos (sq_pos_of_pos ha) (by norm_num)) (sub_pos.mpr hsq)
  have hgap := hermite_series_gap a hs hsr.le hS hR
  linarith

/-- Conditional radial-tail certificate. The hypotheses expose both the standard
    Hermite expansion and the elementary Gaussian coefficient evaluation.
    There is no assumed monotonicity, comparison conclusion, or new axiom. -/
theorem radial_tail_certificate (a : ℕ → ℝ) {c s r Cs Cr : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (hsr : s < r)
    (ha : a 0 = (c / 2) * Real.exp (-c / 2))
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    ((c / 2) * Real.exp (-c / 2)) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs ∧
      Cs < Cr := by
  have hapos : 0 < a 0 := by
    rw [ha]
    exact mul_pos (div_pos hc (by norm_num)) (Real.exp_pos _)
  constructor
  · simpa only [ha] using hermite_series_gap a hs hsr.le hS hR
  · exact hermite_series_strict a hs hsr hapos hS hR

end StarVarianceChallenge
