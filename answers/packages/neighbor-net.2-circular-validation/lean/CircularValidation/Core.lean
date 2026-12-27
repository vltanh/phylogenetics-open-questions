module

public import Mathlib.Tactic
public import Mathlib.Probability.Moments.SubGaussian

set_option autoImplicit false
@[expose] public section

noncomputable section

namespace CircularValidation

open scoped BigOperators

abbrev Distance (n : ℕ) := Fin n → Fin n → ℝ
abbrev Chord (n : ℕ) := Fin n × Fin n
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

def isDissimilarity {n : ℕ} (d : Distance n) : Prop :=
  (∀ i j, d i j = d j i) ∧ ∀ i, d i i = 0

def inOrder {n : ℕ} (σ : Order n) (d : Distance n) : Distance n :=
  fun i j => d (σ i) (σ j)

def within {n : ℕ} (ε : ℝ) (d d' : Distance n) : Prop :=
  ∀ i j, |d i j - d' i j| ≤ ε

def chords (n : ℕ) : Finset (Chord n) :=
  Finset.univ.filter fun p => p.1 < p.2

def after {n : ℕ} (a : Fin n) : Fin n :=
  ⟨(a.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

def splitDistance {n : ℕ} (p : Chord n) (x y : Fin n) : ℝ :=
  if (p.1 < x ∧ x ≤ p.2) ↔ (p.1 < y ∧ y ≤ p.2) then 0 else 1

def coefficient {n : ℕ} (d : Distance n) (p : Chord n) : ℝ :=
  let (i, j) := p
  (d i j + d (after i) (after j) - d i (after j) - d (after i) j) / 2

def reconstruct {n : ℕ} (w : Chord n → ℝ) : Distance n :=
  fun x y => ∑ p ∈ chords n, w p * splitDistance p x y

def circular {n : ℕ} (d : Distance n) : Prop :=
  ∃ w : Chord n → ℝ, (∀ p ∈ chords n, 0 ≤ w p) ∧ reconstruct w = d

def crossing {n : ℕ} (p q : Chord n) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨
  (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

structure Quartet (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  e : Fin n

def Quartet.distinct {n : ℕ} (q : Quartet n) : Prop :=
  [q.a, q.b, q.c, q.e].Nodup

def witness {n : ℕ} (p q : Chord n) : Quartet n :=
  if p.1 < q.1 then ⟨after p.1, after q.1, after p.2, after q.2⟩
  else ⟨after q.1, after p.1, after q.2, after p.2⟩

def gap {n : ℕ} (d : Distance n) (q : Quartet n) : ℝ :=
  let x := d q.a q.b + d q.c q.e
  let y := d q.a q.c + d q.b q.e
  let z := d q.a q.e + d q.b q.c
  max x (max y z) - max (min x y) (max (min x z) (min y z))

def fourPoint {n : ℕ} (d : Distance n) : Prop :=
  ∀ q : Quartet n, q.distinct → gap d q = 0

def strongestPair {n : ℕ} (w : Chord n → ℝ) (p q : Chord n) : Prop :=
  p ∈ chords n ∧ q ∈ chords n ∧ crossing p q ∧
  ∀ u ∈ chords n, ∀ v ∈ chords n, crossing u v → min (w u) (w v) ≤ min (w p) (w q)

def rejectsOrder {n : ℕ} (ε : ℝ) (d : Distance n) : Prop :=
  ∃ p ∈ chords n, coefficient d p < -2 * ε

def reportsError {n : ℕ} (ε : ℝ) (d observed : Distance n) (q : Quartet n) : Prop :=
  (∃ p ∈ chords n, 2 * ε < |coefficient observed p - coefficient d p|) ∨
    (circular d ∧ rejectsOrder ε observed) ∨
    (fourPoint d ∧ q.distinct ∧ 4 * ε < gap observed q)

def misorderedTree : Distance 5 :=
  let reordered : Fin 5 → Fin 5 := ![0, 1, 3, 4, 2]
  fun i j => (if i = j then 0 else 2) +
    2 * splitDistance (0, 2) (reordered i) (reordered j) +
    3 * splitDistance (0, 3) (reordered i) (reordered j)

end CircularValidation
end
