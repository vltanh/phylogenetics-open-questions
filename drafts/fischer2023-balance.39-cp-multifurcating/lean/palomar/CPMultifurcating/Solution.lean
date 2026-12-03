module
public import CPMultifurcating.Main
public noncomputable section
namespace CPMultifurcatingChallenge
open CPMultifurcating Filter Topology
open scoped BigOperators

theorem fullComparison (s : Scheme) (k : ℕ) (hk : 2≤k) (t u : Tree) (ht : allowed k t) (hu : allowed k u) : (rank s k t<rank s k u ↔ ordinal t<ordinal u) ∧ (rank s k t=rank s k u ↔ Same t u) := by
  apply CPMultifurcating.fullComparison <;> assumption

theorem extrema (s : Scheme) (k n : ℕ) (hk : 2≤k) (hn : 1≤n) (t : Tree) (ha : allowed k t) (h : leaves t=n) : rank s k (balanced k n)≤rank s k t ∧ rank s k t≤rank s k (caterpillar n) ∧ (rank s k t=rank s k (balanced k n) ↔ Same t (balanced k n)) ∧ (rank s k t=rank s k (caterpillar n) ↔ Same t (caterpillar n)) := by
  apply CPMultifurcating.extrema <;> assumption

theorem extremizersAdmissible (k n : ℕ) (hk : 2≤k) (hn : 1≤n) : allowed k (balanced k n) ∧ leaves (balanced k n)=n ∧ allowed k (caterpillar n) ∧ leaves (caterpillar n)=n := by
  apply CPMultifurcating.extremizersAdmissible <;> assumption

theorem unrestrictedStar (s : Scheme) (k n : ℕ) (hk : 2≤k) (hn : 1≤n) (h : n≤k) : Same (balanced k n) (star n) ∧ rank s k (star n)=n := by
  apply CPMultifurcating.unrestrictedStar <;> assumption

theorem binaryPowerMinimum (s : Scheme) (k h : ℕ) (hk : 2≤k) (t : Tree) (ht : allowed 2 t) (hn : leaves t=2^h) : rank s k (perfect h)≤rank s k t ∧ (rank s k (perfect h)=rank s k t ↔ Same t (perfect h)) := by
  apply CPMultifurcating.binaryPowerMinimum <;> assumption

theorem capRecursion (s : Scheme) : ∃ G : List (ℕ × ℕ) → ℕ × ℕ, (∀ a b, a.Perm b → G a=G b) ∧ ∀ t, unaryFree t → nodeData s t=G (t.children.map (nodeData s)) := by
  apply CPMultifurcating.capRecursion <;> assumption

theorem binomialCost (k : ℕ) (hk : 2≤k) (t : Tree) (ha : allowed k t) : binomialSteps k t ≤ (2*leaves t-2)*k := by
  apply CPMultifurcating.binomialCost <;> assumption

theorem compressedComparison (U : Tree → Prop) (label : Tree → ℕ) (closed : ∀ t, U t → ∀ u ∈ t.children, U u) (valid : ∀ t, U t → unaryFree t) (order : respects U label) (t u : Tree) (ht : U t) (hu : U u) : label t<label u ↔ ordinal t<ordinal u := by
  apply CPMultifurcating.compressedComparison <;> assumption

theorem ordinalType : (∀ t, unaryFree t → ordinal t<epsilonZero) ∧ ∃ encode : {a : Ordinal.{0} // a<epsilonZero} → Tree, (∀ a, unaryFree (encode a)) ∧ ∀ a b, a.val<b.val ↔ ordinal (encode a)<ordinal (encode b) := by
  apply CPMultifurcating.ordinalType <;> assumption

theorem noIntegerOrder : ¬∃ f : Tree → ℤ, ∀ t u, unaryFree t → unaryFree u → (ordinal t<ordinal u ↔ f t<f u) := by
  apply CPMultifurcating.noIntegerOrder <;> assumption
end CPMultifurcatingChallenge
