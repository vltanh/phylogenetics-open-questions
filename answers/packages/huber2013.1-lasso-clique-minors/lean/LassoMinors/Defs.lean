import Mathlib

/-!
Finite cord graphs and leaf-labelled rooted trees.  `LassoTree` is the
combinatorial representation given by Huber--Popescu's published Theorem 7.1:
each internal vertex has at least two children, disjoint leaf sets, and a
cord between every two child leaf sets.  The metric theorem is background,
not an axiom or a claim re-proved in this project.
-/
-- BEGIN SHARED DEFINITIONS
namespace LassoMinors

variable {α : Type*} [DecidableEq α]

def Cross (G : SimpleGraph α) (A B : Finset α) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

/-- The usual nonempty, induced-subgraph connectivity criterion by cuts. -/
def Connected (G : SimpleGraph α) (S : Finset α) : Prop :=
  S.Nonempty ∧ ∀ A : Finset α, A ⊆ S → A.Nonempty → A ≠ S →
    Cross G A (S \ A)

def Union {k : ℕ} (B : Fin k → Finset α) : Finset α :=
  Finset.univ.biUnion B

/-- An actual finite leaf-labelled rooted tree satisfying the child-edge criterion. -/
inductive LassoTree (G : SimpleGraph α) : Finset α → Type _
  | leaf (a : α) : LassoTree G {a}
  | node {k : ℕ} (hk : 2 ≤ k) (B : Fin k → Finset α)
      (child : ∀ i, LassoTree G (B i))
      (disjoint : ∀ i j, i ≠ j → Disjoint (B i) (B j))
      (adjacent : ∀ i j, i ≠ j → Cross G (B i) (B j)) :
      LassoTree G (Union B)

/-- A tree with its root exposed and its root degree prescribed. -/
structure RootedLasso (G : SimpleGraph α) (S : Finset α) (k : ℕ) where
  arity : 2 ≤ k
  part : Fin k → Finset α
  child : ∀ i, LassoTree G (part i)
  cover : Union part = S
  disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  adjacent : ∀ i j, i ≠ j → Cross G (part i) (part j)

/-- Standard disjoint connected branch sets for a complete-graph minor. -/
structure CliqueModel (G : SimpleGraph α) (S : Finset α) (k : ℕ) where
  part : Fin k → Finset α
  subset : ∀ i, part i ⊆ S
  connected : ∀ i, Connected G (part i)
  disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  adjacent : ∀ i j, i ≠ j → Cross G (part i) (part j)

def Covers {G : SimpleGraph α} {S : Finset α} {k : ℕ}
    (M : CliqueModel G S k) : Prop := Union M.part = S

def RootSpectrum (G : SimpleGraph α) (S : Finset α) : Set ℕ :=
  {k | 2 ≤ k ∧ Nonempty (RootedLasso G S k)}

def MinorSpectrum (G : SimpleGraph α) (S : Finset α) : Set ℕ :=
  {k | 2 ≤ k ∧ Nonempty (CliqueModel G S k)}

/-- All clique-minor orders, including zero and one: its maximum is Hadwiger's number. -/
def HadwigerSpectrum (G : SimpleGraph α) (S : Finset α) : Set ℕ :=
  {k | Nonempty (CliqueModel G S k)}

end LassoMinors
-- END SHARED DEFINITIONS
