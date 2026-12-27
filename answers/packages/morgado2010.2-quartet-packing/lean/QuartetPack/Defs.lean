module
public import Mathlib
@[expose] public noncomputable section
namespace QuartetPack
open Finset
open scoped Classical

variable {X I : Type*}

def Apart (a b c : X) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def Nested (H : Set (Set X)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A

def Three (H : Set (Set X)) (a b c : X) : Prop :=
  ∃ A ∈ H, a ∈ A ∧ b ∈ A ∧ c ∉ A

structure Binary (H : Set (Set X)) : Prop where
  root : Set.univ ∈ H
  leaf : ∀ x, {x} ∈ H
  nested : Nested H
  resolved : ∀ a b c, Apart a b c → Three H a b c ∨ Three H a c b ∨ Three H b c a

structure Local (r : X → X → X → Prop) : Prop where
  swap : ∀ a b c, r a b c → r b a c
  irr : ∀ a b, ¬ r a b a
  self : ∀ a c, a ≠ c → r a a c
  thin : ∀ a b c, r a b c → ¬ r a c b
  total : ∀ a b c, Apart a b c → r a b c ∨ r a c b ∨ r b c a
  sat : ∀ a b c d, Apart a b c → d ≠ a → d ≠ b → d ≠ c →
    r a b c → r a d c ∨ r a b d

def ball (r : X → X → X → Prop) (a b : X) : Set X := {x | ¬ r a b x}

def clusters (r : X → X → X → Prop) : Set (Set X) :=
  {A | A = Set.univ ∨ ∃ a b, A = ball r a b}

def Side (H : Set (Set X)) (a b c d : X) : Prop :=
  ∃ A ∈ H, a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A

def Edge (H : Set (Set X)) (a b c d : X) : Prop :=
  Side H a b c d ∨ Side H c d a b

def anchored (H : Set (Set X)) : Set (Set (Option X)) :=
  {A | ∃ S ∈ H, A = some '' S}

def query (r : X → X → X → Prop) (a b c d : X) : Prop :=
  (r a b c ∧ r a b d) ∨ (r c d a ∧ r c d b)

structure MetricRanks (m : X → X → ℕ) : Prop where
  symm : ∀ a b, m a b = m b a
  diag : ∀ a, m a a = 0
  pos : ∀ a b, a ≠ b → 0 < m a b
  tri : ∀ a b c, Apart a b c →
    (m a b = m a c ∧ m a c > m b c) ∨
    (m a b = m b c ∧ m b c > m a c) ∨
    (m a c = m b c ∧ m b c > m a b)

def compareRank (m : X → X → ℕ) (a b c : X) : Prop := m a b < m a c

def eq20 (m : X → X → ℕ) (a b c d : X) : Prop :=
  (m a c > m a b ∧ m b d > m a b) ∨ (m a c > m c d ∧ m b d > m c d)

def bit (p : Prop) : ℕ := if p then 1 else 0

def loss (s : Finset I) (hit : I → Prop) : ℕ := ∑ i ∈ s, bit (¬hit i)

def thresholds (a b c : Prop) : ℕ :=
  bit (¬(a ∨ b ∨ c)) + bit (¬((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)))

inductive Pack (hit : I → Prop) : Finset I → ℕ → ℕ → Prop
  | rest (s) : Pack hit s 0 (loss s hit)
  | step {s k v} (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hi : i ∉ s) (hj : j ∉ s) (hl : l ∉ s)
    (bad : ¬(hit i ∧ hit j ∧ hit l)) (tail : Pack hit s k v) :
    Pack hit (insert i (insert j (insert l s))) (k+1) (v + thresholds (hit i) (hit j) (hit l))

inductive Zone
  | left
  | right
  | outside

open Zone

def crosses (u v a b c d : Zone) : Prop :=
  a = u ∧ b = u ∧ c ≠ u ∧ d ≠ u ∧ (c = v ∨ d = v)

def award (a b c d : Zone) : Prop :=
  crosses left right a b c d ∨ crosses left right c d a b ∨
  crosses right left a b c d ∨ crosses right left c d a b

def both (a b c d : Zone) : Prop :=
  (a = left ∧ b = left ∧ c = right ∧ d = right) ∨
  (a = right ∧ b = right ∧ c = left ∧ d = left)

def incidence (u v a b c d : Zone) : ℕ :=
  bit (a = u ∧ b = u ∧ c = v ∧ d ≠ u) + bit (a = u ∧ b = u ∧ d = v ∧ c ≠ u)

def atNode (A B : Set X) (x : X) : Zone :=
  if x ∈ A then left else if x ∈ B then right else outside

def seen (H : Set (Set X)) (S : Set X) (a b c d : X) : Prop :=
  Side H a b c d ∧ (c ∈ S ∨ d ∈ S)

def earns (H : Set (Set X)) (S : Set X) (a b c d : X) : Prop :=
  seen H S a b c d ∨ seen H S c d a b

structure Subtree (H : Set (Set X)) (A : Set X) : Prop where
  top : A ∈ H
  inside : ∀ C ∈ H, C ⊆ A

end QuartetPack
