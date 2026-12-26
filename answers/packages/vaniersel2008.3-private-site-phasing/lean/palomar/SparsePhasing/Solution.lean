module

public import SparsePhasing.Results

@[expose] public section

namespace SparsePhasingChallenge

open SparsePhasing

variable {n m b : ℕ}

/-- Lemma 1. Forced gametes and common parity exactly describe the four-gamete test. -/
theorem pair_condition_iff (G : Matrix n m) (H : Phasing n m) (resolves : Resolves G H)
    (a b : Fin m) :
    (∃ z : Bool × Bool, ∀ h ∈ Haplotypes H, (h a, h b) ≠ z) ↔
      PairConditions G H a b := by
  exact SparsePhasing.pair_condition_iff G H resolves a b

/-- Theorem 2. Every shared phase outside a doubleton is determined. -/
theorem forced_shared_pattern (G : Matrix n m) (bounded : TwoPerColumn G)
    (H K : Phasing n m) (perfectH : PerfectNormalized G H) (perfectK : PerfectNormalized G K)
    (i : Fin n) (ordinary : ∀ j, ¬ DoubletonPair G i j) (a : Fin m) (shared : Shared G i a) :
    (H i).1 a = (K i).1 a := by
  exact SparsePhasing.forced_shared_pattern G bounded H K perfectH perfectK i ordinary a shared

/-- Theorem 2. Sharing both heterozygous rows makes normalized shared patterns agree. -/
theorem doubleton_agreement (G : Matrix n m) (bounded : TwoPerColumn G)
    (H : Phasing n m) (perfect : PerfectNormalized G H)
    (i j : Fin n) (doubleton : DoubletonPair G i j) (a : Fin m) (shared : Shared G i a) :
    (H i).1 a = (H j).1 a := by
  exact SparsePhasing.doubleton_agreement G bounded H perfect i j doubleton a shared

/-- Theorem 2. Distinct feasible doubleton rows require private heterozygosity. -/
theorem doubleton_count_le_private (G : Matrix n m) (bounded : TwoPerColumn G)
    (distinct : Function.Injective G) (feasible : ∃ H, PerfectNormalized G H) :
    DoubletonCount G ≤ PrivateCount G := by
  exact SparsePhasing.doubleton_count_le_private G bounded distinct feasible

/-- Theorem 2. After fixing the row-order convention, there is at most one phasing at p = 0. -/
theorem unique_without_private (G : Matrix n m) (bounded : TwoPerColumn G)
    (distinct : Function.Injective G) (noPrivate : PrivateCount G = 0)
    (H K : Phasing n m) (perfectH : PerfectNormalized G H) (perfectK : PerfectNormalized G K) :
    H = K := by
  exact SparsePhasing.unique_without_private G bounded distinct noPrivate H K perfectH perfectK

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
  exact SparsePhasing.private_pattern_compression G bounded distinct A feasible

/-- Theorem 4. The candidate haplotype has a carrier clique in some decomposition bag. -/
theorem carrier_has_bag (G : Matrix n m) (T : Decomposition n b) (w : ℕ)
    (valid : ValidDecomposition G T w) (h : Haplotype m) :
    ∃ v, Carrier G h ⊆ T.bag v := by
  exact SparsePhasing.carrier_has_bag G T w valid h

/-- Theorem 4. Charging every haplotype at a bag containing its carrier counts its union once. -/
theorem assigned_cost_eq (G : Matrix n m) (T : Decomposition n b) (H : Phasing n m)
    (resolves : Resolves G H) (owner : Haplotype m → Fin b)
    (contains : ∀ h, Carrier G h ⊆ T.bag (owner h)) :
    AssignedCost T H owner = (Haplotypes H).card := by
  exact SparsePhasing.assigned_cost_eq G T H resolves owner contains

/-- Theorem 4. Width and local domain sizes bound the number of bag assignments. -/
theorem bag_assignment_count (k w : ℕ) (A : Fin (w + 1) → Type) [∀ i, Fintype (A i)]
    (bound : ∀ i, Fintype.card (A i) ≤ 2 ^ (k - 1)) :
    Fintype.card (∀ i, A i) ≤ 2 ^ ((k - 1) * (w + 1)) := by
  exact SparsePhasing.bag_assignment_count k w A bound

/-- Theorem 3. Upper bound on assignments to the private sites before normalization. -/
theorem private_assignment_count (p : ℕ) :
    Fintype.card (Fin p → Bool) = 2 ^ p := by
  exact SparsePhasing.private_assignment_count p

/-- Theorem 3. At most d choices for each of d doubletons bound the residual search. -/
theorem compressed_assignment_count (d : ℕ) (A : Fin d → Type) [∀ i, Fintype (A i)]
    (bound : ∀ i, Fintype.card (A i) ≤ max 1 d) :
    Fintype.card (∀ i, A i) ≤ (max 1 d) ^ d := by
  exact SparsePhasing.compressed_assignment_count d A bound

/-- Theorem 4. Agreement on adjacent bag intersections gives a unique global phasing. -/
theorem coherent_iff_global (G : Matrix n m) (T : Decomposition n b) (w : ℕ)
    (valid : ValidDecomposition G T w) (X : LocalPhasing T m) :
    Coherent T X ↔ ∃! H : Phasing n m, ∀ v i, X v i = H i.val := by
  exact SparsePhasing.coherent_iff_global G T w valid X

end SparsePhasingChallenge
