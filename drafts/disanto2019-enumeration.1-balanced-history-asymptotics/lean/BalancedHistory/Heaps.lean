/- Generic tree/history and heap foundations adapted with attribution from
   disanto2015-coalescent.2-extremal-history-growth, PR #319. -/
import BalancedHistory.Arithmetic
import BalancedHistory.Trees

namespace BalancedHistory
open Finset

theorem heapCount_leaf (k : ℕ) : heapCount .leaf k = 1 := by
  exact Fintype.card_punit

theorem heapCount_fork (l r : Tree) (k : ℕ) :
    heapCount (.fork l r) k =
      ∑ j ∈ range k, heapCount l (j + 1) * heapCount r (j + 1) := by
  change Fintype.card (Σ j : Fin k, Heap l (j.val + 1) × Heap r (j.val + 1)) = _
  simp only [Fintype.card_sigma, Fintype.card_prod, heapCount]
  exact Fin.sum_univ_eq_sum_range (fun j => Fintype.card (Heap l (j + 1)) * Fintype.card (Heap r (j + 1))) k

theorem heapLabel_lt (t : Tree) {k : ℕ} (h : Heap t k) (u : Node t) :
    heapLabel t h u < k := by
  induction t generalizing k with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      rcases u with _ | (u | u)
      · exact h.1.isLt
      · exact lt_of_lt_of_le (ihl h.2.1 u) h.1.isLt
      · exact lt_of_lt_of_le (ihr h.2.2 u) h.1.isLt

theorem heapLabel_antitone (t : Tree) {k : ℕ} (h : Heap t k) (u v : Node t)
    (huv : Above t u v) : heapLabel t h v ≤ heapLabel t h u := by
  induction t generalizing k with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      rcases u with _ | (u | u)
      · rcases v with _ | (v | v)
        · exact le_rfl
        · exact Nat.le_of_lt_succ (heapLabel_lt l h.2.1 v)
        · exact Nat.le_of_lt_succ (heapLabel_lt r h.2.2 v)
      · rcases v with _ | (v | v)
        · exact False.elim huv
        · exact ihl h.2.1 u v huv
        · exact False.elim huv
      · rcases v with _ | (v | v)
        · exact False.elim huv
        · exact False.elim huv
        · exact ihr h.2.2 u v huv

theorem heapLabel_injective (t : Tree) (k : ℕ) :
    Function.Injective (fun h : Heap t k => heapLabel t h) := by
  induction t generalizing k with
  | leaf =>
      intro a b _
      change PUnit at a b
      exact Subsingleton.elim a b
  | fork l r ihl ihr =>
      rintro ⟨a, al, ar⟩ ⟨b, bl, br⟩ hab
      have hroot : a = b := Fin.ext (congrFun hab none)
      subst b
      have hl : al = bl := ihl _ (funext (fun u => congrFun hab (some (.inl u))))
      have hr : ar = br := ihr _ (funext (fun u => congrFun hab (some (.inr u))))
      subst bl
      subst br
      rfl

theorem hook_pos (t : Tree) : 0 < hook t := by
  induction t with
  | leaf => decide
  | fork l r ihl ihr => exact Nat.mul_pos (Nat.mul_pos (by omega) ihl) ihr

/-- A finite version of the hook/order-polytope lower bound, proved directly
from sums of powers, without assuming a hook-length formula. -/
theorem hook_heap_lower (t : Tree) (k : ℕ) :
    k ^ nodes t ≤ hook t * heapCount t k := by
  induction t generalizing k with
  | leaf => simp [nodes, hook, heapCount_leaf]
  | fork l r ihl ihr =>
      have hterm : ∀ j ∈ range k,
          (j + 1) ^ (nodes l + nodes r) ≤
            (hook l * hook r) * (heapCount l (j + 1) * heapCount r (j + 1)) := by
        intro j _
        calc
          _ = (j + 1) ^ nodes l * (j + 1) ^ nodes r := pow_add _ _ _
          _ ≤ (hook l * heapCount l (j + 1)) * (hook r * heapCount r (j + 1)) :=
            Nat.mul_le_mul (ihl _) (ihr _)
          _ = _ := by ring
      calc
        k ^ nodes (.fork l r) ≤
            (nodes l + nodes r + 1) * ∑ j ∈ range k, (j + 1) ^ (nodes l + nodes r) :=
          power_sum_lower k (nodes l + nodes r)
        _ ≤ (nodes l + nodes r + 1) * ∑ j ∈ range k,
            (hook l * hook r) * (heapCount l (j + 1) * heapCount r (j + 1)) :=
          Nat.mul_le_mul_left _ (sum_le_sum hterm)
        _ = hook (.fork l r) * heapCount (.fork l r) k := by
          rw [heapCount_fork, ← mul_sum]
          simp only [hook]
          ring

end BalancedHistory
