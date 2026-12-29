module

public import Mathlib

/-!
Finite jump-chain and count experiments. No distribution table is assumed by
the merger counter. A quartet is recorded at the first merger involving two
of its four surviving lineages. Masks encode disjoint sets of original leaves.
-/
@[expose] public section
namespace StarVariance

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

/-- Pearson chi-squared tail at rational threshold t. On count total m>0 this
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

end StarVariance
