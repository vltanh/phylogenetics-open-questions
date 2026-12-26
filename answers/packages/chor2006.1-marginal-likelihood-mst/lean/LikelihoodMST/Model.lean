module

public import Mathlib

@[expose] public section

namespace LikelihoodMST

open scoped BigOperators
open Filter

/-- A rooted combinatorial tree uses an absorbing parent pointer at the root. -/
structure Rooted (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n

def Rooted.valid {n : ℕ} (T : Rooted n) : Prop :=
  T.parent T.root = T.root ∧ ∀ v, ∃ j : ℕ, (T.parent^[j]) v = T.root

def Rooted.adj {n : ℕ} (T : Rooted n) (u v : Fin n) : Prop :=
  u ≠ v ∧ (T.parent u = v ∨ T.parent v = u)

noncomputable def Rooted.degree {n : ℕ} (T : Rooted n) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (T.adj v)).card

structure Phylogeny (m n : ℕ) where
  tree : Rooted n
  leaf : Fin m ↪ Fin n

def Phylogeny.valid {m n : ℕ} (T : Phylogeny m n) : Prop :=
  T.tree.valid ∧ (∀ v, T.tree.degree v = 1 ↔ v ∈ Set.range T.leaf) ∧
    ∀ v, v ∉ Set.range T.leaf → 3 ≤ T.tree.degree v

def Phylogeny.binary {m n : ℕ} (T : Phylogeny m n) : Prop :=
  ∀ v, v ∉ Set.range T.leaf → T.tree.degree v = 3

abbrev Alignment (m k r : ℕ) := Fin m → Fin k → Fin r

noncomputable def cutoff (r : ℕ) : ℝ := 1 - 1 / (r : ℝ)

noncomputable def transition {r : ℕ} (p : ℝ) (x y : Fin r) : ℝ :=
  if x = y then 1 - p else p / (r - 1 : ℕ)

def allowed {n : ℕ} (r : ℕ) (T : Rooted n) (p : Fin n → ℝ) : Prop :=
  ∀ v, v ≠ T.root → 0 ≤ p v ∧ p v ≤ cutoff r

def column {m k r : ℕ} (A : Alignment m k r) (j : Fin k) : Fin m → Fin r :=
  fun i => A i j

/-- The sum is the exact column probability with the uniform root factor removed. -/
noncomputable def modifiedProbability {m n r : ℕ} (T : Phylogeny m n)
    (p : Fin n → ℝ) (x : Fin m → Fin r) : ℝ := by
  classical
  exact ∑ h : Fin n → Fin r,
    if (∀ i, h (T.leaf i) = x i) then
      ∏ v ∈ Finset.univ.erase T.tree.root, transition (p v) (h (T.tree.parent v)) (h v)
    else 0

def positiveLikelihood {m n k r : ℕ} (T : Phylogeny m n)
    (p : Fin n → ℝ) (A : Alignment m k r) : Prop :=
  ∀ j, 0 < modifiedProbability T p (column A j)

/-- Used with `positiveLikelihood`, so the real logarithms have positive arguments. -/
noncomputable def cost {m n k r : ℕ} (T : Phylogeny m n) (p : Fin n → ℝ)
    (A : Alignment m k r) : ℝ := ∑ j, - Real.log (modifiedProbability T p (column A j))

noncomputable def ordinaryCost {m n k r : ℕ} (T : Phylogeny m n) (p : Fin n → ℝ)
    (A : Alignment m k r) : ℝ := cost T p A + (k : ℝ) * Real.log r

def distance {m k r : ℕ} (A : Alignment m k r) (a b : Fin m) : ℕ :=
  (Finset.univ.filter (fun j => A a j ≠ A b j)).card

noncomputable def fittedProbability (r k d : ℕ) : ℝ := min ((d : ℝ)/k) (cutoff r)

noncomputable def pairWeight (r k d : ℕ) : ℝ :=
  let p := fittedProbability r k d
  Neg.neg (Real.log ((1-p)^(k-d) * (p / (r-1 : ℕ))^d))

def integerKey (r k d : ℕ) : ℕ := min (r*d) ((r-1)*k)

/-- A spanning tree has one original observed taxon at each vertex. -/
abbrev Spanning (m : ℕ) := Rooted m

def keyCost {m k r : ℕ} (A : Alignment m k r) (G : Spanning m) : ℕ :=
  ∑ v ∈ Finset.univ.erase G.root, integerKey r k (distance A (G.parent v) v)

def isMinimum {m k r : ℕ} (A : Alignment m k r) (G : Spanning m) : Prop :=
  G.valid ∧ ∀ H : Spanning m, H.valid → keyCost A G ≤ keyCost A H

noncomputable def spanningCost {m k r : ℕ} (A : Alignment m k r) (G : Spanning m) : ℝ :=
  ∑ v ∈ Finset.univ.erase G.root, pairWeight r k (distance A (G.parent v) v)

noncomputable def spanningPattern {m k r : ℕ} (A : Alignment m k r)
    (G : Spanning m) (x : Fin m → Fin r) : ℝ :=
  ∏ v ∈ Finset.univ.erase G.root,
    transition (fittedProbability r k (distance A (G.parent v) v)) (x (G.parent v)) (x v)

def nextIndex {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val+1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def factor (m : ℕ) : ℝ := 2*(1-1/(m : ℝ))

noncomputable def optimum {m k r : ℕ} (A : Alignment m k r) : ℝ :=
  sInf {c : ℝ | ∃ (n : ℕ) (T : Phylogeny m n) (p : Fin n → ℝ),
    T.valid ∧ allowed r T.tree p ∧ positiveLikelihood T p A ∧ c = cost T p A}

def singletonAlignment (m k r : ℕ) [NeZero r] : Alignment m k r :=
  fun i j => if i.val = j.val then 1 else 0

noncomputable def eventMass {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (weights : ∀ i, Ω i → ℝ) (event : (∀ i, Ω i) → Bool) : ℝ :=
  ∑ x : (∀ i, Ω i), if event x then (∏ i, weights i (x i)) else 0

end LikelihoodMST
