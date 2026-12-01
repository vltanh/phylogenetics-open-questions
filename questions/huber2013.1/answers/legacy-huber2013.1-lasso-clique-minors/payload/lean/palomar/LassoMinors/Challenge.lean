import Mathlib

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

namespace LassoMinorsChallenge
open LassoMinors
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

theorem tree_exists_iff_connected (S : Finset α) :
    Nonempty (LassoTree G S) ↔ Connected G S := by
  sorry

theorem complete_model {S : Finset α} {k : ℕ} (hS : Connected G S)
    (hk : 0 < k) (M : CliqueModel G S k) :
    ∃ N : CliqueModel G S k, Covers N := by
  sorry

theorem root_degree_iff_clique_model {S : Finset α} {k : ℕ}
    (hS : Connected G S) (hk : 2 ≤ k) :
    Nonempty (RootedLasso G S k) ↔ Nonempty (CliqueModel G S k) := by
  sorry

theorem root_spectrum_eq_minor_spectrum {S : Finset α} (hS : Connected G S) :
    RootSpectrum G S = MinorSpectrum G S := by
  sorry

theorem root_degree_downward_closed {S : Finset α} {k m : ℕ}
    (hS : Connected G S) (hm : 2 ≤ m) (hmk : m ≤ k)
    (hT : Nonempty (RootedLasso G S k)) : Nonempty (RootedLasso G S m) := by
  sorry

theorem local_root_can_move_to_global {A S : Finset α} {k : ℕ}
    (hS : Connected G S) (hAS : A ⊆ S) (hT : Nonempty (RootedLasso G A k)) :
    Nonempty (RootedLasso G S k) := by
  sorry

theorem maximum_root_degree_eq_hadwiger {S : Finset α} (hS : Connected G S)
    (hsize : 2 ≤ S.card) :
    sSup (RootSpectrum G S) = sSup (HadwigerSpectrum G S) := by
  sorry

theorem root_spectrum_eq_interval {S : Finset α} (hS : Connected G S)
    (hsize : 2 ≤ S.card) :
    RootSpectrum G S = Set.Icc 2 (sSup (HadwigerSpectrum G S)) := by
  sorry

end LassoMinorsChallenge
