module
public import CPMultifurcating.Defs
public noncomputable section
namespace CPMultifurcating

theorem fullComparison (s : Scheme) (k : ℕ) (hk : 2≤k) (t u : Tree) (ht : allowed k t) (hu : allowed k u) : (rank s k t<rank s k u ↔ ordinal t<ordinal u) ∧ (rank s k t=rank s k u ↔ Same t u) := by
  sorry

theorem extrema (s : Scheme) (k n : ℕ) (hk : 2≤k) (hn : 1≤n) (t : Tree) (ha : allowed k t) (h : leaves t=n) : rank s k (balanced k n)≤rank s k t ∧ rank s k t≤rank s k (caterpillar n) ∧ (rank s k t=rank s k (balanced k n) ↔ Same t (balanced k n)) ∧ (rank s k t=rank s k (caterpillar n) ↔ Same t (caterpillar n)) := by
  sorry

theorem extremizersAdmissible (k n : ℕ) (hk : 2≤k) (hn : 1≤n) : allowed k (balanced k n) ∧ leaves (balanced k n)=n ∧ allowed k (caterpillar n) ∧ leaves (caterpillar n)=n := by
  sorry

theorem unrestrictedStar (s : Scheme) (k n : ℕ) (hk : 2≤k) (hn : 1≤n) (h : n≤k) : Same (balanced k n) (star n) ∧ rank s k (star n)=n := by
  sorry

theorem binaryPowerMinimum (s : Scheme) (k h : ℕ) (hk : 2≤k) (t : Tree) (ht : allowed 2 t) (hn : leaves t=2^h) : rank s k (perfect h)≤rank s k t ∧ (rank s k (perfect h)=rank s k t ↔ Same t (perfect h)) := by
  sorry

theorem capRecursion (s : Scheme) : ∃ G : List (ℕ × ℕ) → ℕ × ℕ, (∀ a b, a.Perm b → G a=G b) ∧ ∀ t, unaryFree t → nodeData s t=G (t.children.map (nodeData s)) := by
  sorry

theorem binomialCost (k : ℕ) (hk : 2≤k) (t : Tree) (ha : allowed k t) : binomialSteps k t ≤ (2*leaves t-2)*k := by
  sorry

theorem compressedComparison (U : Tree → Prop) (label : Tree → ℕ) (closed : ∀ t, U t → ∀ u ∈ t.children, U u) (valid : ∀ t, U t → unaryFree t) (order : respects U label) (t u : Tree) (ht : U t) (hu : U u) : label t<label u ↔ ordinal t<ordinal u := by
  sorry

theorem ordinalType : (∀ t, unaryFree t → ordinal t<epsilonZero) ∧ ∃ encode : {a : Ordinal.{0} // a<epsilonZero} → Tree, (∀ a, unaryFree (encode a)) ∧ ∀ a b, a.val<b.val ↔ ordinal (encode a)<ordinal (encode b) := by
  sorry

theorem noIntegerOrder : ¬∃ f : Tree → ℤ, ∀ t u, unaryFree t → unaryFree u → (ordinal t<ordinal u ↔ f t<f u) := by
  sorry

end CPMultifurcating
