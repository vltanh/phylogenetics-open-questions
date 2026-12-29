import Mathlib

namespace NJRadius

abbrev Pair := ℕ × ℕ

def pairs (n : ℕ) : List Pair :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => i < j).map fun j => (i, j)

def dimension (n : ℕ) : ℕ := (pairs n).length
abbrev Vec (n : ℕ) := Fin (dimension n) → ℚ
abbrev Data (n : ℕ) := Fin (dimension n) → ℝ
abbrev Trace := List Pair
abbrev Weights := List (ℕ × ℚ)

def pairAt (n : ℕ) (i : Fin (dimension n)) : Pair := (pairs n)[i]

def dot {n : ℕ} (a : Vec n) (x : Data n) : ℝ := ∑ i, (a i : ℝ) * x i

def qdot {n : ℕ} (a b : Vec n) : ℚ := ∑ i, a i * b i

def normSq {n : ℕ} (x : Data n) : ℝ := ∑ i, (x i) ^ 2

structure State (n : ℕ) where
  labels : List ℕ
  distance : ℕ → ℕ → Vec n

-- A label is the bit mask of its original taxa. The distance entries are
-- coefficient vectors in the ORIGINAL unordered-pair coordinates.
def initialState (n : ℕ) : State n where
  labels := (List.range n).map fun i => 2 ^ i
  distance := fun i j k =>
    if i = j then 0 else
      if pairAt n k = (min i j, max i j) then 1 else 0

def qForm {n : ℕ} (s : State n) (p : Pair) : Vec n := fun k =>
  ((s.labels.length : ℚ) - 2) * s.distance p.1 p.2 k -
    (∑ j ∈ Finset.range s.labels.length, s.distance p.1 j k) -
    (∑ j ∈ Finset.range s.labels.length, s.distance p.2 j k)

def remaining {n : ℕ} (s : State n) (p : Pair) : List ℕ :=
  (List.range s.labels.length).filter fun i => i ≠ p.1 ∧ i ≠ p.2

def reduce {n : ℕ} (s : State n) (p : Pair) : State n :=
  let keep := remaining s p
  { labels := keep.map (fun i => s.labels.getD i 0) ++
      [Nat.lor (s.labels.getD p.1 0) (s.labels.getD p.2 0)]
    distance := fun i j k =>
      if i = j then 0
      else if i < keep.length ∧ j < keep.length then
        s.distance (keep.getD i 0) (keep.getD j 0) k
      else if i < keep.length then
        (s.distance (keep.getD i 0) p.1 k +
         s.distance (keep.getD i 0) p.2 k - s.distance p.1 p.2 k) / 2
      else
        (s.distance (keep.getD j 0) p.1 k +
         s.distance (keep.getD j 0) p.2 k - s.distance p.1 p.2 k) / 2 }

def allTraces (m : ℕ) : ℕ → List Trace
  | 0 => [[]]
  | fuel + 1 => (pairs m).flatMap fun p =>
      (allTraces (m - 1) fuel).map fun h => p :: h

def selectionRows {n : ℕ} (s : State n) (p : Pair) : List (Vec n) :=
  (pairs s.labels.length).map fun q => fun k => qForm s q k - qForm s p k

def traceRows {n : ℕ} (s : State n) : Trace → List (Vec n)
  | [] => []
  | p :: h => selectionRows s p ++ traceRows (reduce s p) h

def canonicalSplit (n mask : ℕ) : ℕ := min mask (2 ^ n - 1 - mask)

def traceSplits {n : ℕ} (s : State n) : Trace → List ℕ
  | [] => []
  | p :: h =>
    canonicalSplit n (Nat.lor (s.labels.getD p.1 0) (s.labels.getD p.2 0)) ::
      traceSplits (reduce s p) h

def correct (n : ℕ) (splits : List ℕ) (h : Trace) : Prop :=
  ((traceSplits (initialState n) h).all fun a => decide (a ∈ splits)) = true

instance correctDecidable (n : ℕ) (splits : List ℕ) (h : Trace) :
    Decidable (correct n splits h) := by
  unfold correct
  infer_instance

def admissible (n : ℕ) (h : Trace) (x : Data n) : Prop :=
  ∀ j : Fin (traceRows (initialState n) h).length,
    0 ≤ dot ((traceRows (initialState n) h)[j]) x

def pendant (n u : ℕ) : Vec n := fun k =>
  if (pairAt n k).1 = u ∨ (pairAt n k).2 = u then 1 else 0

def splitVector (n mask : ℕ) : Vec n := fun k =>
  if mask.testBit (pairAt n k).1 ≠ mask.testBit (pairAt n k).2 then 1 else 0

def model (n : ℕ) (splits : List ℕ) (lengths pendants : ℕ → ℝ) : Data n := fun k =>
  (∑ u ∈ Finset.range n, pendants u * (pendant n u k : ℝ)) +
  ∑ t ∈ Finset.range splits.length,
    lengths t * (splitVector n (splits.getD t 0) k : ℝ)

def weightAt (w : Weights) (i : ℕ) : ℚ :=
  ((w.filter fun t => t.1 = i).map Prod.snd).sum

def certificateForm (n : ℕ) (h : Trace) (w : Weights) : Vec n := fun k =>
  -∑ j : Fin (traceRows (initialState n) h).length,
    weightAt w j * ((traceRows (initialState n) h)[j]) k

def gap (n : ℕ) (splits : List ℕ) (a : Vec n) : ℚ :=
  ∑ t ∈ Finset.range splits.length,
    qdot a (splitVector n (splits.getD t 0))

def Certificate (n : ℕ) (splits : List ℕ) (radiusSq : ℚ)
    (h : Trace) (w : Weights) : Prop :=
  let a := certificateForm n h w
  (∀ j : Fin (traceRows (initialState n) h).length, 0 ≤ weightAt w j) ∧
  (∀ u ∈ Finset.range n, qdot a (pendant n u) = 0) ∧
  (∀ t ∈ Finset.range splits.length,
    0 ≤ qdot a (splitVector n (splits.getD t 0))) ∧
  0 < gap n splits a ∧ 0 < qdot a a ∧
  radiusSq * qdot a a ≤ (gap n splits a) ^ 2

instance certificateDecidable (n : ℕ) (splits : List ℕ) (r : ℚ)
    (h : Trace) (w : Weights) : Decidable (Certificate n splits r h w) := by
  unfold Certificate
  infer_instance

-- These are the split sets in numeric-complement convention.
def fiveSplits : List ℕ := [3, 7]
def caterpillarSplits : List ℕ := [3, 7, 15]
def balancedSplits : List ℕ := [3, 12, 15]

-- Concrete labelled reference metrics include positive pendant lengths.
def unitModel (n : ℕ) (splits : List ℕ) : Data n :=
  model n splits (fun _ => 1) (fun _ => 1)


def qnormSq {n : ℕ} (x : Vec n) : ℚ := ∑ i, (x i) ^ 2

def unitVector (n : ℕ) (splits : List ℕ) : Vec n := fun k =>
  (∑ u ∈ Finset.range n, pendant n u k) +
  ∑ t ∈ Finset.range splits.length, splitVector n (splits.getD t 0) k

def rationalAdmissible (n : ℕ) (h : Trace) (x : Vec n) : Prop :=
  ∀ j : Fin (traceRows (initialState n) h).length,
    0 ≤ qdot ((traceRows (initialState n) h)[j]) x

def SafeSquared (n : ℕ) (splits : List ℕ) (r : ℝ) : Prop :=
  ∀ (l p : ℕ → ℝ) (e : Data n)
    (i : Fin (allTraces n (n - 3)).length),
    (∀ t ∈ Finset.range splits.length, 1 ≤ l t) →
    (∀ u ∈ Finset.range n, 0 < p u) →
    (∀ k, 0 ≤ model n splits l p k + e k) →
    normSq e < r →
    admissible n ((allTraces n (n - 3))[i])
      (fun k => model n splits l p k + e k) →
    correct n splits ((allTraces n (n - 3))[i])

def fiveError : Vec 5 :=
  ![0, 1/3, 0, -1/3, 1/3, 0, -1/3, -2/3, 0, 2/3]
def caterpillarError : Vec 6 :=
  ![8/11, -8/11, 0, 0, 0, 0, -4/11, -2/11, -2/11,
    4/11, 2/11, 2/11, 0, 0, 0]
def balancedError : Vec 6 :=
  ![8/9, -4/9, -4/9, 0, 0, 0, 0, -4/9, -4/9,
    0, 2/9, 2/9, 2/9, 2/9, 0]
def fiveTrace : Trace := [(0,1), (0,1)]
def caterpillarTrace : Trace := [(4,5), (3,4), (0,2)]
def balancedTrace : Trace := [(2,3), (2,3), (0,2)]

def RationalWitness (n : ℕ) (splits : List ℕ) (r : ℚ)
    (h : Trace) (e : Vec n) : Prop :=
  (∃ i : Fin (allTraces n (n - 3)).length,
    (allTraces n (n - 3))[i] = h) ∧ ¬ correct n splits h ∧ qnormSq e = r ∧
  (∀ k, 0 < unitVector n splits k + e k) ∧
  rationalAdmissible n h (fun k => unitVector n splits k + e k) ∧
  rationalAdmissible n h
    (fun k => unitVector n splits k + (101/100 : ℚ) * e k)

instance rationalAdmissibleDecidable (n : ℕ) (h : Trace) (x : Vec n) :
    Decidable (rationalAdmissible n h x) := by
  unfold rationalAdmissible
  infer_instance

instance rationalWitnessDecidable (n : ℕ) (splits : List ℕ) (r : ℚ)
    (h : Trace) (e : Vec n) : Decidable (RationalWitness n splits r h e) := by
  unfold RationalWitness
  infer_instance

end NJRadius
