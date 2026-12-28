import Mathlib

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace QuintetKernelChallenge

/-- The 15 binary unrooted trees on five ordered taxa. Coordinate i omits taxon i;
0,1,2 stand for ab|cd, ac|bd, ad|bc on the remaining sorted four taxa. -/
def word : Fin 15 → Fin 5 → Fin 3 :=
  ![![0, 0, 0, 2, 2],
    ![1, 1, 2, 0, 1],
    ![2, 2, 1, 1, 0],
    ![0, 0, 0, 1, 1],
    ![1, 1, 1, 0, 2],
    ![2, 2, 2, 2, 0],
    ![0, 0, 0, 0, 0],
    ![2, 1, 1, 1, 2],
    ![1, 2, 2, 2, 1],
    ![1, 1, 0, 0, 0],
    ![2, 0, 1, 1, 1],
    ![0, 2, 2, 2, 2],
    ![2, 2, 0, 0, 0],
    ![1, 0, 2, 1, 1],
    ![0, 1, 1, 2, 2]]

variable {X : Type*} [Fintype X] [DecidableEq X]

def outside (q : Finset X) : Finset X := Finset.univ \ q

/-- A fifth taxon whose quintet contains an error distinct from q. -/
noncomputable def contaminated (E : Finset (Finset X)) (q : Finset X) : Finset X := by
  classical
  exact (outside q).filter (fun x => ∃ e ∈ E.erase q, e ⊆ insert x q)

def voteSet (q : Finset X) (vote : X → Option (Fin 3)) (a : Fin 3) : Finset X :=
  (outside q).filter (fun x => vote x = some a)

/-- Necessary domain test; no truncated subtraction. -/
def Allowed (q : Finset X) (vote : X → Option (Fin 3))
    (observed : Fin 3) (k : ℕ) (a : Fin 3) : Prop :=
  (outside q).card + (if a = observed then 0 else 1) ≤
    (voteSet q vote a).card + k

end QuintetKernelChallenge

namespace QuintetKernelChallenge

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem local_distance :
    ∀ (a b : Fin 15) (i : Fin 5),
      (∀ j : Fin 5, j ≠ i → word a j = word b j) → a = b := by sorry

theorem clean_vote_unique (a : Fin 15) (i : Fin 5) (q : Fin 5 → Fin 3)
    (h : ∀ j : Fin 5, j ≠ i → q j = word a j) :
    ∃! v : Fin 3, ∃ b : Fin 15,
      (∀ j : Fin 5, j ≠ i → q j = word b j) ∧ word b i = v := by sorry

theorem contaminating_taxon {e q : Finset X} {x : X}
    (he : e.card = q.card) (hne : e ≠ q) (hs : e ⊆ insert x q) : x ∈ e := by sorry

theorem contamination_bound (E : Finset (Finset X)) (q : Finset X)
    (hE : ∀ e ∈ E, e.card = q.card) :
    (contaminated E q).card ≤ (E.erase q).card := by sorry

theorem wrong_votes_le (E : Finset (Finset X)) (q : Finset X)
    (vote : X → Option (Fin 3)) (truth a : Fin 3) (hne : a ≠ truth)
    (hclean : ∀ x ∈ outside q, x ∉ contaminated E q → vote x = some truth) :
    (voteSet q vote a).card ≤ (contaminated E q).card := by sorry

theorem necessary_vote_bound (E : Finset (Finset X)) (q : Finset X)
    (vote : X → Option (Fin 3)) (truth observed : Fin 3) (k : ℕ)
    (hE : ∀ e ∈ E, e.card = q.card) (hk : E.card ≤ k)
    (hm : q ∈ E ↔ truth ≠ observed)
    (hclean : ∀ x ∈ outside q, x ∉ contaminated E q → vote x = some truth) :
    Allowed q vote observed k truth := by sorry

theorem unique_domain (E : Finset (Finset X)) (q : Finset X)
    (vote : X → Option (Fin 3)) (truth observed : Fin 3) (k : ℕ)
    (hE : ∀ e ∈ E, e.card = q.card) (hk : E.card ≤ k)
    (hm : q ∈ E ↔ truth ≠ observed)
    (hclean : ∀ x ∈ outside q, x ∉ contaminated E q → vote x = some truth)
    (hn : 2 * k ≤ (outside q).card) :
    ∀ a : Fin 3, Allowed q vote observed k a ↔ a = truth := by sorry

end QuintetKernelChallenge
