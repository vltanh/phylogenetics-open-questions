import BalancedBound

namespace LargeMinimalQuartets.Balanced

/-- Counts obtained by an arbitrary binary composition expression with the three
    consecutive-quartet seeds of orders 3, 4, and 5. -/
inductive RecursiveCount : Nat → Nat → Prop
  | seed (n : Nat) (low : 3 ≤ n) (high : n ≤ 5) : RecursiveCount n (n-3)
  | join {a b x y : Nat} : RecursiveCount a x → RecursiveCount b y →
      RecursiveCount (a+b) (x+y+(a-1)*(b-1))

private theorem seed_bound (n : Nat) (low : 3 ≤ n) (high : n ≤ 5) (h : Nat) :
    n-3 + (h+1)*n + 1 ≤ pairs n + 2^(h+1) := by
  have orders : n=3 ∨ n=4 ∨ n=5 := by omega
  induction h with
  | zero => rcases orders with rfl | rfl | rfl <;> decide
  | succ h ih =>
    by_cases early : h < 2
    · have level : h=0 ∨ h=1 := by omega
      rcases level with rfl | rfl <;> rcases orders with rfl | rfl | rfl <;> decide
    · have growth : 2^3 ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.succ_mul (h+1),Nat.pow_succ 2 (h+1)]
      omega

/-- The affine upper bounds hold simultaneously for all dyadic levels and all
    compositions, whether or not their child orders are balanced. -/
theorem recursive_bounds {n q : Nat} (r : RecursiveCount n q) :
    3 ≤ n ∧ q ≤ pairs n ∧
    ∀ h, q + (h+1)*n + 1 ≤ pairs n + 2^(h+1) := by
  induction r with
  | seed n low high =>
    refine ⟨low,?_,seed_bound n low high⟩
    have orders : n=3 ∨ n=4 ∨ n=5 := by omega
    rcases orders with rfl | rfl | rfl <;> decide
  | @join a b x y _ _ left right =>
    obtain ⟨a3,xpair,hx⟩ := left
    obtain ⟨b3,ypair,hy⟩ := right
    have deficit := composition_deficit (a := a) (b := b) (by omega) (by omega)
    refine ⟨by omega,by omega,?_⟩
    intro h
    cases h with
    | zero =>
      simp only [Nat.zero_add,Nat.one_mul,Nat.pow_one]
      omega
    | succ h =>
      have childA := hx h
      have childB := hy h
      rw [Nat.succ_mul (h+1),Nat.mul_add,Nat.pow_succ 2 (h+1)]
      omega

/-- The exact balanced formula is attained and bounds every count of the same order
    arising from these seeds and joins. -/
theorem optimal_recursive_count (n : Nat) (hn : 3 ≤ n) :
    ∃ q, RecursiveCount n q ∧
      pairs n + 2^(n.log2+1) = q + (n.log2+1)*n + 1 ∧
      ∀ s, RecursiveCount n s → s ≤ q := by
  obtain ⟨q,built,eq⟩ := exact_all_orders RecursiveCount RecursiveCount.seed
    (fun _ _ _ _ _ _ ra rb => RecursiveCount.join ra rb) n hn
  refine ⟨q,built,eq,?_⟩
  intro s hs
  have bound := (recursive_bounds hs).2.2 n.log2
  omega

end LargeMinimalQuartets.Balanced
