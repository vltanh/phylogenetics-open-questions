module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS
