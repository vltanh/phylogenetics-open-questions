module
public import QuartetApprox.TreeWordProfileLookup
@[expose] public section
namespace QuartetApprox.TreeWordPredictOrder

def position (x a b : Nat) : Fin 3 := if x<a then 0 else if x<b then 1 else 2
def values (whereX : Fin 3) (x a b : Nat) : Fin 3 → Nat :=
  ![![x,a,b],![a,x,b],![a,b,x]] whereX
def query (whereX : Fin 3) (x a b : Nat) :=
  [values whereX x a b 0,values whereX x a b 1,values whereX x a b 2]

theorem values_bound (whereX : Fin 3) (x a b n : Nat) (hx : x<n) (ha : a<n) (hb : b<n) :
    ∀ i,values whereX x a b i<n := by
  intro i
  fin_cases whereX <;> fin_cases i <;> simp [values] <;> assumption

/-- The inserted leaf's three possible positions give the original
increasing triplet, since the two anchors are already ordered. -/
theorem values_strict (x a b : Nat) (hab : a<b) (hxa : x≠a) (hxb : x≠b) :
    TreeWordTripleData.StrictTriple (values (position x a b) x a b 0)
      (values (position x a b) x a b 1) (values (position x a b) x a b 2) := by
  by_cases h1 : x<a <;> by_cases h2 : x<b <;>
    simp [position,h1,h2,values,TreeWordTripleData.StrictTriple] <;> omega

theorem query_sorted (x a b : Nat) (hab : a<b) (hxa : x≠a) (hxb : x≠b) :
    (query (position x a b) x a b).Pairwise (·≤·) := by
  have hs := values_strict x a b hab hxa hxb
  simp only [TreeWordTripleData.StrictTriple] at hs
  simp only [query]
  simp
  omega

theorem query_perm (x a b : Nat) : (query (position x a b) x a b).Perm [x,a,b] := by
  by_cases h1 : x<a
  · simp [position,h1,query,values]
  · by_cases h2 : x<b
    · simpa [position,h1,h2,query,values] using List.Perm.swap x a [b]
    · have hp : [a,b,x].Perm [x,a,b] :=
        ((List.Perm.swap x b []).cons a).trans (List.Perm.swap x a [b])
      simpa [position,h1,h2,query,values] using hp

/-- The finite insertion-order branch is exactly the source's mergeSort
query; no alternative triplet ordering or profile convention is used. -/
theorem query_eq_sort (x a b : Nat) (hab : a<b) (hxa : x≠a) (hxb : x≠b) :
    query (position x a b) x a b=[x,a,b].mergeSort (·≤·) :=
  ((query_perm x a b).trans (List.mergeSort_perm _ _).symm).eq_of_pairwise'
    (query_sorted x a b hab hxa hxb) (List.pairwise_mergeSort' (·≤·) _)

end QuartetApprox.TreeWordPredictOrder
