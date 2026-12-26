module

public import SparsePhasing.Defs

@[expose] public section

namespace SparsePhasing

variable {n m b : ℕ}

/-- Lemma 1. Forced gametes and common parity exactly describe the four-gamete test. -/
theorem pair_condition_iff (G : Matrix n m) (H : Phasing n m) (resolves : Resolves G H)
    (a b : Fin m) :
    (∃ z : Bool × Bool, ∀ h ∈ Haplotypes H, (h a, h b) ≠ z) ↔
      PairConditions G H a b := by
  sorry

/-- Theorem 2. Every shared phase outside a doubleton is determined. -/
theorem forced_shared_pattern (G : Matrix n m) (bounded : TwoPerColumn G)
    (H K : Phasing n m) (perfectH : PerfectNormalized G H) (perfectK : PerfectNormalized G K)
    (i : Fin n) (ordinary : ∀ j, ¬ DoubletonPair G i j) (a : Fin m) (shared : Shared G i a) :
    (H i).1 a = (K i).1 a := by
  sorry

/-- Theorem 2. Sharing both heterozygous rows makes normalized shared patterns agree. -/
theorem doubleton_agreement (G : Matrix n m) (bounded : TwoPerColumn G)
    (H : Phasing n m) (perfect : PerfectNormalized G H)
    (i j : Fin n) (doubleton : DoubletonPair G i j) (a : Fin m) (shared : Shared G i a) :
    (H i).1 a = (H j).1 a := by
  sorry

/-- Theorem 2. Distinct feasible doubleton rows require private heterozygosity. -/
theorem doubleton_count_le_private (G : Matrix n m) (bounded : TwoPerColumn G)
    (distinct : Function.Injective G) (feasible : ∃ H, PerfectNormalized G H) :
    DoubletonCount G ≤ PrivateCount G := by
  sorry

/-- Theorem 2. After fixing the row-order convention, there is at most one phasing at p = 0. -/
theorem unique_without_private (G : Matrix n m) (bounded : TwoPerColumn G)
    (distinct : Function.Injective G) (noPrivate : PrivateCount G = 0)
    (H K : Phasing n m) (perfectH : PerfectNormalized G H) (perfectK : PerfectNormalized G K) :
    H = K := by
  sorry

/-- Theorem 3. At most d patterns per doubleton suffice at fixed private alleles.
The first haplotype of its leader stores the pattern and the fixed off-pattern columns. -/
theorem private_pattern_compression (G : Matrix n m) (bounded : TwoPerColumn G)
    (distinct : Function.Injective G) (A : Phasing n m) (feasible : PerfectNormalized G A) :
    ∃ candidates : (Fin n) → Finset (Haplotype m),
      (∀ i, Leader G i → (candidates i).card ≤ DoubletonCount G) ∧
      ∀ H : Phasing n m, PerfectNormalized G H → SamePrivate G A H →
        ∃ K : Phasing n m, PerfectNormalized G K ∧ SamePrivate G A K ∧
          (∀ i, Leader G i → (K i).1 ∈ candidates i) ∧
          (Haplotypes K).card ≤ (Haplotypes H).card := by
  sorry

/-- Theorem 4. The candidate haplotype has a carrier clique in some decomposition bag. -/
theorem carrier_has_bag (G : Matrix n m) (T : Decomposition n b) (w : ℕ)
    (valid : ValidDecomposition G T w) (h : Haplotype m) :
    ∃ v, Carrier G h ⊆ T.bag v := by
  sorry

/-- Theorem 4. Charging every haplotype at a bag containing its carrier counts its union once. -/
theorem assigned_cost_eq (G : Matrix n m) (T : Decomposition n b) (H : Phasing n m)
    (resolves : Resolves G H) (owner : Haplotype m → Fin b)
    (contains : ∀ h, Carrier G h ⊆ T.bag (owner h)) :
    AssignedCost T H owner = (Haplotypes H).card := by
  sorry

/-- Theorem 4. Width and local domain sizes bound the number of bag assignments. -/
theorem bag_assignment_count (k w : ℕ) (A : Fin (w + 1) → Type) [∀ i, Fintype (A i)]
    (bound : ∀ i, Fintype.card (A i) ≤ 2 ^ (k - 1)) :
    Fintype.card (∀ i, A i) ≤ 2 ^ ((k - 1) * (w + 1)) := by
  sorry

/-- Theorem 3. Upper bound on assignments to the private sites before normalization. -/
theorem private_assignment_count (p : ℕ) :
    Fintype.card (Fin p → Bool) = 2 ^ p := by
  sorry

/-- Theorem 3. At most d choices for each of d doubletons bound the residual search. -/
theorem compressed_assignment_count (d : ℕ) (A : Fin d → Type) [∀ i, Fintype (A i)]
    (bound : ∀ i, Fintype.card (A i) ≤ max 1 d) :
    Fintype.card (∀ i, A i) ≤ (max 1 d) ^ d := by
  sorry

/-- Theorem 4. Agreement on adjacent bag intersections gives a unique global phasing. -/
theorem coherent_iff_global (G : Matrix n m) (T : Decomposition n b) (w : ℕ)
    (valid : ValidDecomposition G T w) (X : LocalPhasing T m) :
    Coherent T X ↔ ∃! H : Phasing n m, ∀ v i, X v i = H i.val := by
  sorry

end SparsePhasing
