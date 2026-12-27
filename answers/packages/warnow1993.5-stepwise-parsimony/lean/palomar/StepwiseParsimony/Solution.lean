import StepwiseParsimony.Defs

open scoped BigOperators
open StepwiseParsimony

namespace StepwiseParsimonyChallenge

/-- Lemma 1, expressed as an extension of a tree attaining the prefix score lower bound. -/
theorem perfect_binary_extension {m k : ℕ} (data : ℕ → Fin m → Bool)
    (w : Fin m → ℝ) (hw : ∀ j, 0 < w j)
    (t stock : Tree) (ht : t.Valid k) (hs : stock.Valid (k + 1))
    (hp : score (binaryCost w hw) data t k = binaryLower w data k)
    (hf : score (binaryCost w hw) data stock (k + 1) = binaryLower w data (k + 1)) :
    ∃ u, u.Valid (k + 1) ∧ t.Graft u k ∧
      score (binaryCost w hw) data u (k + 1) = binaryLower w data (k + 1) := by
  sorry

/-- First assertion of Theorem 2, exact on all perfect binary prefixes. -/
theorem perfect_binary_greedy {m n : ℕ} (data : ℕ → Fin m → Bool)
    (w : Fin m → ℝ) (hw : ∀ j, 0 < w j)
    (t : ℕ → Tree) (stock : Tree) (ht : Greedy (binaryCost w hw) data t n)
    (hs : stock.Valid n) (hf : score (binaryCost w hw) data stock n = binaryLower w data n) :
    ∀ i, 2 ≤ i → i ≤ n → score (binaryCost w hw) data (t i) i = binaryLower w data i := by
  sorry

/-- The witness in Theorem 2 has optimum 3 and an admissible run of cost 4. -/
theorem five_leaf_witness :
    optimal witnessCost witnessData 5 = 3 ∧
    ∃ t : ℕ → Tree, Greedy witnessCost witnessData t 5 ∧
      score witnessCost witnessData (t 5) 5 = 4 := by
  sorry

/-- The last claim in Theorem 2 uses the complete four-taxon graft neighborhood. -/
theorem up_to_four_exact {A : Type*} [Fintype A]
    (d : LabelCost A) (data : ℕ → A) (t : ℕ → Tree)
    {n : ℕ} (h : Greedy d data t n) (hn : n ≤ 4) :
    score d data (t n) n = optimal d data n := by
  sorry

/-- Equation (1), the bound by nearest earlier taxon distances. -/
theorem predecessor_sum {A : Type*} [Fintype A]
    (d : LabelCost A) (data : ℕ → A) (t : ℕ → Tree)
    {n : ℕ} (h : Greedy d data t n) :
    score d data (t n) n ≤ ∑ i ∈ Finset.Ico 1 n, insertionDistance d data i := by
  sorry

/-- First inequality of Theorem 3. -/
theorem harmonic_bound {A : Type*} [Fintype A]
    (d : LabelCost A) (data : ℕ → A) (t : ℕ → Tree)
    {n : ℕ} (h : Greedy d data t n) :
    score d data (t n) n ≤ harmonicFactor n * optimal d data n := by
  sorry

/-- Prim ordering bound in Theorem 3. -/
theorem prim_bound {A : Type*} [Fintype A]
    (d : LabelCost A) (data : ℕ → A) (t : ℕ → Tree)
    {n : ℕ} (h : Greedy d data t n) (hp : PrimOrder d data n) :
    score d data (t n) n ≤ (2 - 2 / (n : ℝ)) * optimal d data n := by
  sorry

end StepwiseParsimonyChallenge
