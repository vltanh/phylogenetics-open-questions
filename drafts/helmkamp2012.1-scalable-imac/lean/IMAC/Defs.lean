module
public import Mathlib

@[expose] public section
noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace IMAC
open scoped BigOperators

/-- Red and blue leaves are distinguished by their occurrences in the tree. -/
inductive Gene where
  | red : Gene
  | blue : Gene
  | join : ℝ → Gene → Gene → Gene

def redCount : Gene → ℕ
  | .red => 1
  | .blue => 0
  | .join _ l r => redCount l + redCount r

def blueCount : Gene → ℕ
  | .red => 0
  | .blue => 1
  | .join _ l r => blueCount l + blueCount r

def mergeCount : Gene → ℕ
  | .red | .blue => 0
  | .join _ l r => mergeCount l + mergeCount r + 1

/-- Number of original cross-colour pairs first united by this merge. -/
def crossCount (l r : Gene) : ℕ :=
  redCount l * blueCount r + redCount r * blueCount l

/-- Explicit multiset, represented by a list, of cross-pair MRCA times. -/
def pairTimes : Gene → List ℝ
  | .red | .blue => []
  | .join t l r => pairTimes l ++ pairTimes r ++ List.replicate (crossCount l r) t

/-- Compressed evaluator: only the two descendant masses and one accumulated sum. -/
def massSum : Gene → ℝ
  | .red | .blue => 0
  | .join t l r => massSum l + massSum r + (crossCount l r : ℝ) * t

/-- Kingman total jump rate with `k+2` surviving lineages. -/
def rate (k : ℕ) : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2

/-- First tagged-pair coalescence-time moment, by conditioning on the next jump. -/
def taggedFirst : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 / rate (k+1) + (rate (k+1)-1) / rate (k+1) * taggedFirst k

/-- Second tagged-pair moment. Holding time and merger choice are independent. -/
def taggedSecond : ℕ → ℝ
  | 0 => 2
  | k+1 => 2 / rate (k+1)^2 +
      2 * (rate (k+1)-1) / rate (k+1)^2 * taggedFirst k +
      (rate (k+1)-1) / rate (k+1) * taggedSecond k

/-- Products of two tagged-pair times, when the pairs initially share one lineage. -/
def sharedRoot : ℝ := (1/3 : ℝ) * (2/9 + 2/3 + 2) + (2/3) * (2/9 + 1/3)

/-- Products of disjoint tagged pairs in the four-lineage coalescent. -/
def disjointRoot : ℝ := (2/6 : ℝ) * (2/36 + 1/6) +
  (4/6) * (2/36 + 2/6 + sharedRoot)

/-- Shared tagged pairs among `k+3` lineages; unrelated merges are retained. -/
def taggedShared : ℕ → ℝ
  | 0 => sharedRoot
  | k+1 => (4+(rate (k+2)-3)*taggedShared k)/rate (k+2)

/-- Disjoint tagged pairs among `k+4` lineages. -/
def taggedDisjoint : ℕ → ℝ
  | 0 => disjointRoot
  | k+1 => (2+4*taggedShared (k+1)+(rate (k+3)-6)*taggedDisjoint k)/rate (k+3)

/-- `x` is the probability that two conspecific lineages survive to divergence. -/
def sharedMoment (x : ℝ) : ℝ := (1-x)*2 + x*sharedRoot

def disjointMoment (x : ℝ) : ℝ :=
  (1-x)^2*2 + 2*x*(1-x)*sharedRoot + x^2*disjointRoot

/-- Exact unnormalised second-moment numerator, with `a+1` and `b+1` alleles. -/
def momentNumerator (a b : ℕ) (x : ℝ) : ℝ :=
  2 + ((a : ℝ)+(b : ℝ))*sharedMoment x +
    (a : ℝ)*(b : ℝ)*disjointMoment x

def locusSecond (a b : ℕ) (x : ℝ) : ℝ :=
  momentNumerator a b x / (((a : ℝ)+1)*((b : ℝ)+1))

/-- Pair-product table on actual allele-index pairs. -/
def pairKernel {A B : Type*} [DecidableEq A] [DecidableEq B]
    (x : ℝ) (i j : A × B) : ℝ :=
  disjointMoment x + (sharedMoment x-disjointMoment x)*
    ((if i.1=j.1 then 1 else 0)+(if i.2=j.2 then 1 else 0)) +
    (2-2*sharedMoment x+disjointMoment x)*
    (if i.1=j.1 then (if i.2=j.2 then 1 else 0) else 0)

/-- The expectation of a function of the number of failures in independent
Bernoulli trials with possibly unequal failure probabilities. -/
def bernExpect : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => (1-p)*bernExpect ps f + p*bernExpect ps (fun k => f (k+1))

def bernTail (q : ℕ) (ps : List ℝ) : ℝ :=
  bernExpect ps (fun k => if q ≤ k then 1 else 0)

def IsMedian (q : ℕ) (y : Fin (2*q+1) → ℝ) (m : ℝ) : Prop :=
  q+1 ≤ (Finset.univ.filter (fun i => y i ≤ m)).card ∧
  q+1 ≤ (Finset.univ.filter (fun i => m ≤ y i)).card

noncomputable def average {Ω : Type*} (r : ℕ) (X : Fin r → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, X i ω) / (r : ℝ)
end IMAC
-- END SHARED DEFINITIONS
