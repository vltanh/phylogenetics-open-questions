import Mathlib

/-!
The branch bound uses actual finite simple graphs and the handshaking identity.
No bound on branch vertices is a hypothesis.
-/

namespace SteinerRealization

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def leafCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, if G.degree v = 1 then 1 else 0

def branchCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, if 3 ≤ G.degree v then 1 else 0

theorem tree_branch_count_bound (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hG : G.IsTree) : branchCount G + 2 ≤ leafCount G := by
  classical
  have hd (v : V) : 1 ≤ G.degree v := by
    exact hG.connected.preconnected.degree_pos_of_nontrivial v
  have hp (v : V) :
      2 + (if 3 ≤ G.degree v then 1 else 0) ≤
        G.degree v + (if G.degree v = 1 then 1 else 0) := by
    have hdv := hd v
    split_ifs <;> omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hp v)
  have hs' : 2 * Fintype.card V + branchCount G ≤
      (∑ v : V, G.degree v) + leafCount G := by
    simpa [Finset.sum_add_distrib, leafCount, branchCount, Nat.mul_comm]
      using hs
  have he := hG.card_edgeFinset
  have hh := G.sum_degrees_eq_twice_card_edges
  omega

theorem branch_bound_from_terminal_leaves (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (A : Finset V) (hG : G.IsTree)
    (hleaf : ∀ v, G.degree v = 1 → v ∈ A) :
    branchCount G + 2 ≤ A.card := by
  classical
  have hcount : leafCount G ≤ A.card := by
    unfold leafCount
    calc
      (∑ v : V, if G.degree v = 1 then 1 else 0) ≤
          ∑ v : V, if v ∈ A then 1 else 0 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : G.degree v = 1
        · simp [hv, hleaf v hv]
        · simp [hv]
      _ = A.card := by simp
  exact (tree_branch_count_bound G hG).trans hcount

end SteinerRealization
