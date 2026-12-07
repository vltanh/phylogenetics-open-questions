import Mathlib

namespace SparseSDM

abbrev Taxon (n : ℕ) := Fin n
abbrev Vertex (n : ℕ) := Fin (2 * n - 2)
abbrev Distances (n : ℕ) := Taxon n → Taxon n → ℝ

def IsPath {n : ℕ} (adj : Vertex n → Vertex n → Bool)
    (a b : Vertex n) (vertices : List (Vertex n)) : Prop :=
  vertices.head? = some a ∧ vertices.getLast? = some b ∧ vertices.Nodup ∧
    (List.zipWith adj vertices vertices.tail).all id = true

structure BinaryTree (n : ℕ) where
  adj : Vertex n → Vertex n → Bool
  adj_symm : ∀ u v, adj u v = adj v u
  adj_irrefl : ∀ u, adj u u = false
  label : Taxon n ↪ Vertex n
  leaf_degree : ∀ x, (Finset.univ.filter fun v => adj (label x) v = true).card = 1
  branch_degree : ∀ u, (∀ x, label x ≠ u) →
    (Finset.univ.filter fun v => adj u v = true).card = 3
  path : Vertex n → Vertex n → List (Vertex n)
  path_valid : ∀ u v, IsPath adj u v (path u v)
  path_unique : ∀ u v p, IsPath adj u v p → p = path u v
  length : Vertex n → Vertex n → ℝ
  length_symm : ∀ u v, length u v = length v u
  length_pos : ∀ u v, adj u v = true → 0 < length u v

def BinaryTree.dist {n : ℕ} (T : BinaryTree n) (a b : Taxon n) : ℝ :=
  let p := T.path (T.label a) (T.label b)
  (List.zipWith T.length p p.tail).sum

def BinaryTree.InternalEdge {n : ℕ} (T : BinaryTree n) (u v : Vertex n) : Prop :=
  T.adj u v = true ∧ (∀ a, T.label a ≠ u) ∧ (∀ a, T.label a ≠ v)

def BinaryTree.MinInternal {n : ℕ} (T : BinaryTree n) (e : ℝ) : Prop :=
  (∀ u v, T.InternalEdge u v → e ≤ T.length u v) ∧
    ∃ u v, T.InternalEdge u v ∧ T.length u v = e

def BinaryTree.SameTopology {n : ℕ} (T U : BinaryTree n) : Prop :=
  ∃ f : Vertex n ≃ Vertex n,
    (∀ a, f (T.label a) = U.label a) ∧
    (∀ u v, T.adj u v = U.adj (f u) (f v))

structure Mask (n : ℕ) where
  has : Taxon n → Taxon n → Bool
  symm : ∀ x y, has x y = has y x

def Mask.Matching {n : ℕ} (M : Mask n) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → M.has x y = false → M.has x z = false → y = z

def Within {n : ℕ} (M : Mask n) (D : Distances n) (η : ℝ)
    (T : BinaryTree n) : Prop :=
  ∀ a b, a ≠ b → M.has a b = true → |D a b - T.dist a b| ≤ η

def Identifies {n : ℕ} (M : Mask n) : Prop :=
  ∀ T U : BinaryTree n, (∀ a b, a ≠ b → M.has a b = true → T.dist a b = U.dist a b) →
    T.SameTopology U

inductive Split where
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq, Fintype

def Split.pairs : Split → (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
  | .ab_cd => ((0, 1), (2, 3))
  | .ac_bd => ((0, 2), (1, 3))
  | .ad_bc => ((0, 3), (1, 2))

def available {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n) (split : Split) : Prop :=
  let (left, right) := split.pairs
  M.has (q left.1) (q left.2) = true ∧ M.has (q right.1) (q right.2) = true

def pairSum {n : ℕ} (D : Distances n) (q : Fin 4 ↪ Taxon n) (split : Split) : ℝ :=
  let (left, right) := split.pairs
  D (q left.1) (q left.2) + D (q right.1) (q right.2)

def remaining (s t : Split) : Split :=
  if s ≠ .ab_cd ∧ t ≠ .ab_cd then .ab_cd
  else if s ≠ .ac_bd ∧ t ≠ .ac_bd then .ac_bd
  else .ad_bc

noncomputable def decode {n : ℕ} (D : Distances n) (q : Fin 4 ↪ Taxon n)
    (η : ℝ) (s t : Split) : Split :=
  if |pairSum D q s - pairSum D q t| ≤ 4 * η then remaining s t
  else if pairSum D q s < pairSum D q t then s else t

end SparseSDM
