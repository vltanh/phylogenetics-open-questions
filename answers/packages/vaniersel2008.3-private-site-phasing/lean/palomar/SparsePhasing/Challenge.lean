module

public import Mathlib

/-! Draft comparison statements for sparse genotype phasing. -/

@[expose] public section

namespace SparsePhasing

abbrev Matrix (n m : ℕ) := Fin n → Fin m → Fin 3
abbrev Haplotype (m : ℕ) := Fin m → Bool
abbrev Phasing (n m : ℕ) := Fin n → Haplotype m × Haplotype m

variable {n m b : ℕ}

def ConsistentAt (g : Fin 3) (x : Bool) : Prop :=
  g = 2 ∨ g.val = (if x then 1 else 0)

def ResolvesRow (g : Fin m → Fin 3) (h : Haplotype m × Haplotype m) : Prop :=
  ∀ a, ConsistentAt (g a) (h.1 a) ∧ ConsistentAt (g a) (h.2 a) ∧
    (h.1 a ≠ h.2 a ↔ g a = 2)

def Resolves (G : Matrix n m) (H : Phasing n m) : Prop :=
  ∀ i, ResolvesRow (G i) (H i)

noncomputable def Haplotypes (H : Phasing n m) : Finset (Haplotype m) := by
  classical
  exact Finset.univ.biUnion fun i => {(H i).1, (H i).2}

def FourGameteFree (H : Finset (Haplotype m)) : Prop :=
  ∀ a b : Fin m, a ≠ b → ∃ z : Bool × Bool, ∀ h ∈ H, (h a, h b) ≠ z

def Perfect (G : Matrix n m) (H : Phasing n m) : Prop :=
  Resolves G H ∧ FourGameteFree (Haplotypes H)

def HeterozygousRows (G : Matrix n m) (a : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i => G i a = 2

def RowLimit (G : Matrix n m) (k : ℕ) : Prop :=
  ∀ i, (Finset.univ.filter fun a => G i a = 2).card ≤ k

def TwoPerColumn (G : Matrix n m) : Prop :=
  ∀ a, (HeterozygousRows G a).card ≤ 2

def Private (G : Matrix n m) (a : Fin m) : Prop :=
  (HeterozygousRows G a).card = 1

def Shared (G : Matrix n m) (i : Fin n) (a : Fin m) : Prop :=
  G i a = 2 ∧ (HeterozygousRows G a).card = 2

def Reference (G : Matrix n m) (i : Fin n) (a : Fin m) : Prop :=
  (Shared G i a ∧ ∀ s, s < a → ¬ Shared G i s) ∨
    ((∀ s, ¬ Shared G i s) ∧ G i a = 2 ∧ ∀ s, s < a → G i s ≠ 2)

def Normalized (G : Matrix n m) (H : Phasing n m) : Prop :=
  ∀ i a, Reference G i a → (H i).1 a = false

def PerfectNormalized (G : Matrix n m) (H : Phasing n m) : Prop :=
  Perfect G H ∧ Normalized G H

def SamePrivate (G : Matrix n m) (H K : Phasing n m) : Prop :=
  ∀ i a, Private G a → G i a = 2 → (H i).1 a = (K i).1 a

def FromDouble (G : Matrix n m) (i : Fin n) (a b : Fin m) : Prop :=
  G i a = 2 ∧ G i b = 2

def ForcedGamete (G : Matrix n m) (a b : Fin m) (z : Bool × Bool) : Prop :=
  ∃ i, ¬ FromDouble G i a b ∧ ConsistentAt (G i a) z.1 ∧ ConsistentAt (G i b) z.2

def Parity (H : Phasing n m) (i : Fin n) (a b : Fin m) : Bool :=
  (H i).1 a != (H i).1 b

def PairConditions (G : Matrix n m) (H : Phasing n m) (a b : Fin m) : Prop :=
  (∃ z, ¬ ForcedGamete G a b z) ∧
  (∀ i, FromDouble G i a b →
    ∃ z : Bool × Bool, ¬ ForcedGamete G a b z ∧ (z.1 != z.2) ≠ Parity H i a b) ∧
  ∀ i j, FromDouble G i a b → FromDouble G j a b → Parity H i a b = Parity H j a b

def SharedNeighbors (G : Matrix n m) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ a, G i a = 2 ∧ G j a = 2

def DoubletonPair (G : Matrix n m) (i j : Fin n) : Prop :=
  SharedNeighbors G i j ∧
    (∀ u, SharedNeighbors G i u → u = j) ∧ (∀ u, SharedNeighbors G j u → u = i)

def Leader (G : Matrix n m) (i : Fin n) : Prop :=
  ∃ j, i < j ∧ DoubletonPair G i j

noncomputable def DoubletonCount (G : Matrix n m) : ℕ := by
  classical
  exact (Finset.univ.filter (Leader G)).card

noncomputable def PrivateCount (G : Matrix n m) : ℕ := by
  classical
  exact (Finset.univ.filter (Private G)).card

def Compatible (G : Matrix n m) (i j : Fin n) : Prop :=
  ∀ a, G i a = 2 ∨ G j a = 2 ∨ G i a = G j a

noncomputable def Carrier (G : Matrix n m) (h : Haplotype m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∀ a, ConsistentAt (G i a) (h a)

structure Decomposition (n b : ℕ) where
  bag : Fin b → Finset (Fin n)
  parent : Fin b → Option (Fin b)

def BagPath (T : Decomposition n b) (i : Fin n) (source top : Fin b) : Prop :=
  Relation.ReflTransGen (fun x y => T.parent x = some y ∧ i ∈ T.bag x ∧ i ∈ T.bag y)
    source top

def ValidDecomposition (G : Matrix n m) (T : Decomposition n b) (w : ℕ) : Prop :=
  0 < b ∧
  (∀ v, T.parent v = none ↔ v.val = 0) ∧
  (∀ u v, T.parent v = some u → u.val < v.val) ∧
  (∀ v, (T.bag v).card ≤ w + 1) ∧
  (∀ i, ∃ top, i ∈ T.bag top ∧ ∀ v, i ∈ T.bag v → BagPath T i v top) ∧
  ∀ i j, i ≠ j → Compatible G i j → ∃ v, i ∈ T.bag v ∧ j ∈ T.bag v

noncomputable def LocalHaplotypes (H : Phasing n m) (bag : Finset (Fin n)) :
    Finset (Haplotype m) := by
  classical
  exact bag.biUnion fun i => {(H i).1, (H i).2}

noncomputable def AssignedCost (T : Decomposition n b) (H : Phasing n m)
    (owner : Haplotype m → Fin b) : ℕ := by
  classical
  exact ∑ v : Fin b, ((LocalHaplotypes H (T.bag v)).filter fun h => owner h = v).card

abbrev LocalPhasing (T : Decomposition n b) (m : ℕ) :=
  (v : Fin b) → {i : Fin n // i ∈ T.bag v} → Haplotype m × Haplotype m

def Coherent (T : Decomposition n b) (X : LocalPhasing T m) : Prop :=
  ∀ u v, T.parent v = some u → ∀ i (left : i ∈ T.bag u) (right : i ∈ T.bag v),
    X u ⟨i, left⟩ = X v ⟨i, right⟩

end SparsePhasing

namespace SparsePhasingChallenge

open SparsePhasing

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

end SparsePhasingChallenge
