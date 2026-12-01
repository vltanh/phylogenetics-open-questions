module
public import Mathlib
public noncomputable section
namespace CaterpillarMetrics
open scoped BigOperators

inductive Tree where | leaf | node (d : ℕ) (child : Fin d → Tree)
def valid : Tree → Prop
  | .leaf => True
  | .node d f => 2≤d ∧ ∀ i, valid (f i)
def binary : Tree → Prop
  | .leaf => True
  | .node d f => d=2 ∧ ∀ i, binary (f i)
def leaves : Tree → ℕ
  | .leaf => 1
  | .node _ f => (List.ofFn fun i => leaves (f i)).sum
def inside : Tree → ℕ
  | .leaf => 0
  | .node _ f => 1+(List.ofFn fun i => inside (f i)).sum
def height : Tree → ℕ
  | .leaf => 0
  | .node _ f => 1+(List.ofFn fun i => height (f i)).foldl max 0
def fork (a b : Tree) := Tree.node 2 (fun i => if i.val=0 then a else b)
def cat : ℕ → Tree
  | 0 => .leaf
  | 1 => .leaf
  | n+2 => fork .leaf (cat (n+1))
def perfect : ℕ → Tree
  | 0 => .leaf
  | h+1 => fork (perfect h) (perfect h)
def star (n : ℕ) : Tree := if n<2 then .leaf else .node n (fun _ => .leaf)
def code : Tree → List ℕ
  | .leaf => [1,0]
  | .node _ f => 1::(((List.ofFn fun i => code (f i)).mergeSort (·≤·)).flatten++[0])
def rank : Tree → ℕ
  | .leaf => 1
  | .node _ f =>
    let rs := (List.ofFn fun i => rank (f i)).mergeSort (·≥·)
    (rs[0]?.getD 0).choose 2+(rs[1]?.getD 0)+1
def internalLabels : Tree → List ℕ
  | .leaf => []
  | .node d f => rank (.node d f)::(List.ofFn fun i => internalLabels (f i)).flatten
def occ (t : Tree) (r : ℕ) := (internalLabels t).count r
def bin (t : Tree) := ((internalLabels t)++(internalLabels (cat (leaves t)))).toFinset
def lOne (t : Tree) := ∑ r ∈ bin t, Nat.dist (occ t r) (occ (cat (leaves t)) r)
def lTwoSq (t : Tree) := ∑ r ∈ bin t, (Nat.dist (occ t r) (occ (cat (leaves t)) r))^2
def sq (t : Tree) := ∑ r ∈ (internalLabels t).toFinset, (occ t r)^2
def fringeMax (t : Tree) := ((Finset.Icc 1 (leaves t)).filter
    (fun j => j=1 ∨ rank (cat j) ∈ internalLabels t)).sup id

abbrev Clusters := Finset (Finset ℕ)
def below (n i : ℕ) := Finset.Ico i (i+n)
def allClusters : Tree → ℕ → Clusters
  | .leaf,_ => ∅
  | .node d f,offset =>
    let total := (List.ofFn fun i => leaves (f i)).sum
    insert (below total offset) (Finset.univ.biUnion (fun i : Fin d =>
      allClusters (f i) (offset+∑ j : Fin d, if j.val<i.val then leaves (f j) else 0)))
def proper (t : Tree) := (allClusters t 0).erase (below (leaves t) 0)
def orders (n : ℕ) := (List.range n).permutations
def catClusters (xs : List ℕ) := (Finset.Ico 2 xs.length).image (fun j => (xs.take j).toFinset)
def delta (a b : Clusters) := (a\b).card+(b\a).card
def rf (t : Tree) := (((orders (leaves t)).map (fun xs => delta (proper t) (catClusters xs))).min?).getD 0
def sides (clusters : Clusters) (n : ℕ) := clusters.biUnion (fun s =>
  let complement := below n 0 \ s
  if 2≤s.card ∧ 2≤complement.card then {s,complement} else ∅)
def maxRF (n : ℕ) :=
  let h := Nat.log2 (n-1)+1
  let cost := ((List.range h).map fun j => 2*(j+1)+((n+2^j-1)/2^j-2)).min?
  2*n-2-cost.getD 0

def shows (t : Tree) (a b c : ℕ) : Prop := ∃ s ∈ proper t, a∈s ∧ b∈s ∧ c∉s
def tripleCount (t : Tree) (xs : List ℕ) : ℕ := by
  classical
  let n := leaves t
  exact ∑ a ∈ Finset.range n, ∑ b ∈ Finset.Ioo a n, ∑ c ∈ Finset.Ioo b n,
    if (xs.idxOf a>max (xs.idxOf b) (xs.idxOf c) ∧ shows t b c a) ∨
       (xs.idxOf b>max (xs.idxOf a) (xs.idxOf c) ∧ shows t a c b) ∨
       (xs.idxOf c>max (xs.idxOf a) (xs.idxOf b) ∧ shows t a b c) then 0 else 1
def triplets (t : Tree) := (((orders (leaves t)).map (tripleCount t)).min?).getD 0
def toll (sizes : List ℕ) :=
  let a := sizes.mergeSort (·≥·)
  let d := a.length
  let v := fun i : ℕ => a[i]?.getD 0
  (∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ioo i d, v i * (v j).choose 2) +
    ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ioo i d, ∑ k ∈ Finset.Ioo j d, v i*v j*v k
def localTriplets : Tree → ℕ
  | .leaf => 0
  | .node _ f => toll (List.ofFn fun i => leaves (f i))+
      (List.ofFn fun i => localTriplets (f i)).sum
end CaterpillarMetrics

namespace CaterpillarMetricsChallenge
open CaterpillarMetrics Filter Topology
open scoped BigOperators

theorem rootRankIdentity (t : Tree) (ht : binary t) : Nat.dist (rank t) (rank (cat (leaves t)))=rank (cat (leaves t))-rank t := by
  sorry

theorem absoluteHistogram (t : Tree) (ht : binary t) : lOne t=2*(leaves t-fringeMax t) := by
  sorry

theorem tiedEight : ∃ t, binary t ∧ leaves t=8 ∧ code t≠code (perfect 3) ∧ lOne t=lOne (perfect 3) ∧ ∀ u, binary u → leaves u=8 → lOne u≤lOne t := by
  sorry

theorem multiplicityBound (t : Tree) (ht : binary t) : 3*sq t+1≤(leaves t)^2 := by
  sorry

theorem euclideanBound (t : Tree) (ht : binary t) (hn : 2≤leaves t) : 3*lTwoSq t+4≤(leaves t)^2 ∧ (3*lTwoSq t+4=(leaves t)^2 ↔ ∃ h, code t=code (perfect h)) := by
  sorry

theorem rootedRF (t : Tree) (ht : valid t) (hn : 2≤leaves t) : rf t+2*height t=inside t+leaves t-1 := by
  sorry

theorem binaryRF (h : ℕ) (t : Tree) (ht : binary t) (hs : leaves t=2^h) : rf t≤rf (perfect h) ∧ (rf t=rf (perfect h) ↔ code t=code (perfect h)) := by
  sorry

theorem rfMaximum (n : ℕ) (hn : 2≤n) : (∃ t, valid t ∧ leaves t=n ∧ rf t=maxRF n) ∧ ∀ t, valid t → leaves t=n → rf t≤maxRF n := by
  sorry

theorem rootSuppression : code (perfect 2)≠code (cat 4) ∧ ∃ xs ∈ orders 4, sides (proper (perfect 2)) 4=sides (catClusters xs) 4 := by
  sorry

theorem tripletFormula (t : Tree) (h : valid t) : triplets t=localTriplets t ∧ (triplets t=0 ↔ code t=code (cat (leaves t))) := by
  sorry

theorem tripletMaximum (t : Tree) (h : valid t) : triplets t≤(leaves t).choose 3 ∧ (triplets t=(leaves t).choose 3 ↔ code t=code (star (leaves t))) := by
  sorry

theorem binaryTriplets (t : Tree) (ht : binary t) : 2*triplets t≤(leaves t).choose 3 ∧ (2*triplets t=(leaves t).choose 3 ↔ ∃ h, code t=code (perfect h)) := by
  sorry
end CaterpillarMetricsChallenge
