module

public import Mathlib

@[expose] public section

namespace FilteredTopology

open scoped BigOperators

/-- An internal root with an absorbing parent pointer encodes the unrooted edges. -/
structure Tree (n m : ℕ) where
  root : Fin m
  parent : Fin m → Fin m
  leaf : Fin n ↪ Fin m

def Tree.children {n m : ℕ} (t : Tree n m) (v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun w => w ≠ v ∧ t.parent w = v

/-- Connected, acyclic parent pointers, with every degree-one vertex labeled
and no degree-two vertices. The root is internal. -/
def Tree.IsPhylo {n m : ℕ} (t : Tree n m) : Prop :=
  t.parent t.root = t.root ∧
  (∀ v, ∃ j : ℕ, (t.parent^[j]) v = t.root) ∧
  3 ≤ (t.children t.root).card ∧
  (∀ v, (t.children v).card = 0 ↔ ∃ x, t.leaf x = v) ∧
  (∀ v, (t.children v).card ≠ 1)

def Tree.adj {n m : ℕ} (t : Tree n m) (u v : Fin m) : Prop :=
  u ≠ v ∧ (t.parent u = v ∨ t.parent v = u)

def SameTopology {n m m' : ℕ} (t : Tree n m) (t' : Tree n m') : Prop :=
  ∃ f : Fin m ≃ Fin m',
    (∀ u v, t.adj u v ↔ t'.adj (f u) (f v)) ∧
    ∀ x, f (t.leaf x) = t'.leaf x

def Tree.below {n m : ℕ} (t : Tree n m) (v : Fin m) (x : Fin n) : Prop :=
  ∃ j : ℕ, (t.parent^[j]) (t.leaf x) = v

def Tree.split {n m : ℕ} (t : Tree n m) (a b c d : Fin n) : Prop :=
  ∃ v : Fin m, v ≠ t.root ∧
    ((t.below v a ∧ t.below v b ∧ ¬t.below v c ∧ ¬t.below v d) ∨
      (t.below v c ∧ t.below v d ∧ ¬t.below v a ∧ ¬t.below v b))

def Tree.star {n m : ℕ} (t : Tree n m) (a b c d : Fin n) : Prop :=
  ¬t.split a b c d ∧ ¬t.split a c b d ∧ ¬t.split a d b c

structure Parameters (m k : ℕ) where
  rootWeight : Fin k → ℝ
  transition : Fin m → Matrix (Fin k) (Fin k) ℝ

def Parameters.admissible {n m k : ℕ} (p : Parameters m k) (t : Tree n m) : Prop :=
  (∀ s, 0 < p.rootWeight s) ∧ (∑ s, p.rootWeight s) = 1 ∧
    ∀ v, v ≠ t.root →
      (∀ s u, 0 < p.transition v s u) ∧
      (∀ s, (∑ u, p.transition v s u) = 1) ∧
      (p.transition v).det ≠ 0

abbrev Pattern (n k : ℕ) := Fin n → Fin k

def stateCount {n k : ℕ} (x : Pattern n k) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun v => x v = a).card

def informative {n k : ℕ} (x : Pattern n k) : Prop :=
  ∃ a b : Fin k, a ≠ b ∧ 2 ≤ stateCount x a ∧ 2 ≤ stateCount x b

noncomputable def joint {n m k : ℕ} (t : Tree n m) (p : Parameters m k)
    (x : Pattern n k) : ℝ := by
  classical
  exact ∑ h : Fin m → Fin k,
    if (∀ i, h (t.leaf i) = x i) then
      p.rootWeight (h t.root) *
        ∏ v ∈ Finset.univ.erase t.root, p.transition v (h (t.parent v)) (h v)
    else 0

noncomputable def retention {n k : ℕ} (p : Pattern n k → ℝ) : ℝ := by
  classical
  exact ∑ x : Pattern n k, if informative x then p x else 0

noncomputable def filtered {n k : ℕ} (p : Pattern n k → ℝ) (x : Pattern n k) : ℝ := by
  classical
  exact if informative x then p x / retention p else 0

abbrev Contains {k : ℕ} (a : Fin k) :=
  {ij : Fin k × Fin k // ij.1 = a ∨ ij.2 = a}

noncomputable def rectangle {n k : ℕ} (q : Pattern n k → ℝ) (leaves : Fin 6 ↪ Fin n)
    (a b : Fin k) : Matrix (Contains a) (Contains b) ℝ :=
  fun r c =>
    ∑ x : Pattern n k,
      if x (leaves 0) = r.val.1 ∧ x (leaves 1) = r.val.2 ∧
        x (leaves 2) = c.val.1 ∧ x (leaves 3) = c.val.2 ∧
        x (leaves 4) = a ∧ x (leaves 5) = b
      then q x else 0

abbrev StateMatrix (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def PositiveMatrix {k : ℕ} (A : StateMatrix k) : Prop := ∀ i j, 0 < A i j

noncomputable def matched {k : ℕ} (a b : Fin k) (U V W D H : StateMatrix k) :
    Matrix (Contains a) (Contains b) ℝ :=
  fun r c => ∑ s : Fin k, ∑ t : Fin k,
    U s r.val.1 * V s r.val.2 * H s t * W t c.val.1 * D t c.val.2

noncomputable def crossed {k : ℕ} (a b : Fin k) (U V W D H : StateMatrix k) :
    Matrix (Contains a) (Contains b) ℝ :=
  fun r c => ∑ s : Fin k, ∑ t : Fin k,
    U s r.val.1 * V s c.val.1 * W t r.val.2 * D t c.val.2 * H s t

/-- A tree with two cherries whose leaf labels are given in order. -/
def twoCherries (order : Fin 5 ≃ Fin 5) : Tree 5 8 where
  root := 5
  parent := ![6, 6, 5, 7, 7, 5, 5, 5]
  leaf :=
    ⟨fun x => ⟨(order.symm x).val, Nat.lt_trans (order.symm x).isLt (by decide)⟩,
      fun x y h => order.symm.injective (Fin.ext (congrArg (fun i : Fin 8 => i.val) h))⟩

noncomputable def continuousBinary (f : Fin 8 → ℝ) : Parameters 8 2 where
  rootWeight := fun _ => 1 / 2
  transition := fun v s t => if s = t then (1 + f v) / 2 else (1 - f v) / 2

def firstOrder : Fin 5 ≃ Fin 5 :=
  (Equiv.swap (0 : Fin 5) 3).trans (Equiv.swap 1 4)

def secondOrder : Fin 5 ≃ Fin 5 :=
  firstOrder.trans (Equiv.swap 1 2)

noncomputable def firstFidelity : Fin 8 → ℝ :=
  ![1/2, 1/2, 1/4, 1/2, 1/8, 0, 1/2, 7/8]

noncomputable def secondFidelity : Fin 8 → ℝ :=
  ![Real.sqrt (943/2248), Real.sqrt (943/2248), Real.sqrt (5261/26866),
    Real.sqrt (88/273), Real.sqrt (39/154), 0,
    Real.sqrt (3719527/5034677), Real.sqrt (389961/399836)]

end FilteredTopology

namespace FilteredTopologyChallenge

open FilteredTopology

/-- Theorem 1. Observe the rectangle after fixing two distinct anchor states. -/
theorem quartet_ranks {n m k : ℕ} (t : Tree n m) (p : Parameters m k)
    (ht : t.IsPhylo) (hp : p.admissible t)
    (leaves : Fin 6 ↪ Fin n) (a b : Fin k) (hab : a ≠ b) :
    let r := rectangle (filtered (joint t p)) leaves a b
    let fits := t.split (leaves 0) (leaves 1) (leaves 2) (leaves 3) ∨
      t.star (leaves 0) (leaves 1) (leaves 2) (leaves 3)
    (fits → r.rank = k) ∧ (¬fits → r.rank = 2 * k - 1) := by
  sorry

/-- Theorem 2. The actual conditional law identifies the leaf-labeled unrooted topology. -/
theorem topology_recovery {n m m' k : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k)
    (t : Tree n m) (t' : Tree n m') (p : Parameters m k) (p' : Parameters m' k)
    (ht : t.IsPhylo) (ht' : t'.IsPhylo) (hp : p.admissible t) (hp' : p'.admissible t')
    (heq : filtered (joint t p) = filtered (joint t' p')) : SameTopology t t' := by
  sorry

/-- Theorem 3. These positive binary models have equal filtered laws and different trees. -/
theorem five_leaf_collision :
    let t := twoCherries firstOrder
    let t' := twoCherries secondOrder
    let p := continuousBinary firstFidelity
    let p' := continuousBinary secondFidelity
    t.IsPhylo ∧ t'.IsPhylo ∧ p.admissible t ∧ p'.admissible t' ∧
      (∀ v, v ≠ t.root → 0 < firstFidelity v ∧ firstFidelity v < 1) ∧
      (∀ v, v ≠ t'.root → 0 < secondFidelity v ∧ secondFidelity v < 1) ∧
      ¬SameTopology t t' ∧ filtered (joint t p) = filtered (joint t' p') := by
  sorry

end FilteredTopologyChallenge
