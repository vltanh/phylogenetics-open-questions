import BalancedBound
import Compose
import GridBases

namespace LargeMinimalQuartets.Grid

private theorem small (n : Nat) (lo : 3 ≤ n) (hi : n ≤ 5) : Realized n (n-3) := by
  have e : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases e with rfl | rfl | rfl
  · exact Bases.three
  · exact Bases.four
  · exact Bases.five

/-- The realized size has additive deficit O(n log n) from the number of unordered pairs. -/
theorem all_orders (n : Nat) (hn : 3 ≤ n) :
    ∃ q, Realized n q ∧ Balanced.pairs n ≤ q+n*(n.log2+3) :=
  Balanced.bound_all_orders Realized small realized_join n hn

/-- Exact attained size of the balanced construction on every order. -/
theorem exact_all_orders (n : Nat) (hn : 3 ≤ n) :
    ∃ q, Realized n q ∧ Balanced.pairs n + 2^(n.log2+1) = q+(n.log2+1)*n+1 :=
  Balanced.exact_all_orders Realized small realized_join n hn

/-- A specified size is realized at every power of two of order at least four. -/
theorem dyadic (h : Nat) :
    ∃ q, Realized (2^(h+2)) q ∧ Balanced.pairs (2^(h+2)) = q+(h+1)*2^(h+2)+1 :=
  Balanced.dyadic_orders Realized Bases.four realized_join h

private theorem baseline (n : Nat) (hn : 3 ≤ n) : ∃ q, Realized n q ∧ n-3 ≤ q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n≤5
    · exact ⟨_,small n hn h,Nat.le_refl _⟩
    · obtain ⟨r,hr,lr⟩ := ih (n-3) (by omega) (by omega)
      have hreal := realized_join 3 (n-3) 0 r (by decide) (by omega) Bases.three hr
      rw [show 3+(n-3)=n by omega] at hreal
      exact ⟨_,hreal,by simp; omega⟩

/-- The product is floor((n-2)^2/4). It improves the Dietrich--McCartin--Semple
construction by at least n-6 quartets already after one balanced join. -/
theorem improved_quadratic (n : Nat) (hn : 6 ≤ n) :
    ∃ q, Realized n q ∧ ((n-2)/2)*((n-1)/2)+(n-6) ≤ q := by
  let a := n/2
  let b := n-a
  have ha : 3 ≤ a := by dsimp [a]; omega
  have hb : 3 ≤ b := by dsimp [a,b]; omega
  obtain ⟨u,hu,lu⟩ := baseline a ha
  obtain ⟨v,hv,lv⟩ := baseline b hb
  have z := realized_join a b u v ha hb hu hv
  have hsum : a+b=n := by dsimp [a,b]; omega
  rw [hsum] at z
  refine ⟨_,z,?_⟩
  rw [show (n-2)/2 = a-1 by dsimp [a]; omega,
      show (n-1)/2 = b-1 by dsimp [a,b]; omega]
  omega

end LargeMinimalQuartets.Grid
