module

public import Mathlib

@[expose] public section

namespace FilteredNumerical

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

def Tree.below {n m : ℕ} (t : Tree n m) (v : Fin m) (x : Fin n) : Prop :=
  ∃ j : ℕ, (t.parent^[j]) (t.leaf x) = v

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

/-- The full array divided by retention, including its unobserved entries. -/
noncomputable def scaled {n k : ℕ} (p : Pattern n k → ℝ) (x : Pattern n k) : ℝ :=
  p x / retention p

def Tree.edgeSide {n m : ℕ} (t : Tree n m) (S : Finset (Fin n)) : Prop :=
  ∃ v : Fin m, v ≠ t.root ∧
    ((∀ i, i ∈ S ↔ t.below v i) ∨ (∀ i, i ∉ S ↔ t.below v i))

def overwrite {n k : ℕ} (x : Pattern n k) (i : Fin n) (a : Fin k) : Pattern n k :=
  fun j => if j = i then a else x j

def joinWords {n k : ℕ} (S : Finset (Fin n)) (x y : Pattern n k) : Pattern n k :=
  fun i => if i ∈ S then x i else y i

/-- `mask` gives the fixed states; its entries at the two moving positions are ignored. -/
noncomputable def pivot {n k : ℕ} (q : Pattern n k → ℝ) (S : Finset (Fin n))
    (mask : Pattern n k) (i j : Fin n) : Matrix (Fin k) (Fin k) ℝ :=
  fun s u => q (joinWords S (overwrite mask i s) (overwrite mask j u))

def sameInternalLabels {n m k : ℕ} (t : Tree n m) (p p' : Parameters m k) : Prop :=
  ∃ e : Fin m → (Fin k ≃ Fin k),
    (∀ i, e (t.leaf i) = Equiv.refl _) ∧
    (∀ a, p'.rootWeight a = p.rootWeight (e t.root a)) ∧
    ∀ v, v ≠ t.root → ∀ a b,
      p'.transition v a b = p.transition v (e (t.parent v) a) (e v b)

noncomputable def symmetricParameters {m k : ℕ} [NeZero k] (f : Fin m → ℝ) : Parameters m k where
  rootWeight := fun _ => 1 / (k : ℝ)
  transition := fun v s u => (1 - f v) / (k : ℝ) + (if s = u then f v else 0)

def sixStar : Tree 6 7 where
  root := 6
  parent := fun _ => 6
  leaf := ⟨fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩,
    fun _ _ h => Fin.ext (congrArg (fun i : Fin 7 => i.val) h)⟩

noncomputable def starSymmetric (f : Fin 6 → ℝ) : Parameters 7 2 :=
  symmetricParameters (fun v => if h : v.val < 6 then f ⟨v.val, h⟩ else 0)

noncomputable def firstAtom (r : ℝ) : ℝ := 1/2 - r
noncomputable def secondAtom (r : ℝ) : ℝ := 1/2 + 1/(16*r)
noncomputable def tilt (x : ℝ) : ℝ := x^2 * (1-x)^2

noncomputable def fibreRoot (r : ℝ) : ℝ :=
  let a := firstAtom r
  let b := secondAtom r
  let w := (b-1/2)/(b-a)
  (w/tilt a)/(w/tilt a + (1-w)/tilt b)

noncomputable def starFibre (r : ℝ) : Parameters 7 2 where
  rootWeight := ![fibreRoot r, 1-fibreRoot r]
  transition := fun _ => ![![1-firstAtom r, firstAtom r], ![1-secondAtom r, secondAtom r]]

end FilteredNumerical
