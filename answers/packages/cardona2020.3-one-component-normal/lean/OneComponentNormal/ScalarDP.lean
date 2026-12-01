module

public import OneComponentNormal.Scalar

@[expose] public section

namespace OneComponentNormal.Core

open scoped BigOperators

/-- An executable reference evaluator of the three-parameter recurrence.
The fuel bounds recursion depth; this definition does not implement memoization. -/
def scalarDP : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, o, s, d => scalarStep (scalarDP fuel) o s d

/-- The recurrence and its zero-leaf boundary determine all values. This fuel
induction also supplies an explicit sufficient recursion-depth bound. -/
theorem scalarDP_eq_of_recurrence (F : ℕ → ℕ → ℕ → ℕ)
    (hzero : ∀ s d, F 0 s d = 0)
    (hrec : ∀ o s d, F o s d = scalarStep F o s d)
    (fuel o s d : ℕ) (hfuel : 2 * o + s + 2 * d ≤ fuel) :
    scalarDP fuel o s d = F o s d := by
  induction fuel generalizing o s d with
  | zero =>
    have ho : o = 0 := by omega
    simp [scalarDP, ho, hzero]
  | succ fuel ih =>
    rw [scalarDP, hrec]
    unfold scalarStep
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·) rfl
      by_cases hs : s = 0
      · simp [hs]
      · rw [ih o (s - 1) d (by omega)]
    · apply Finset.sum_congr rfl
      intro a ha
      rcases Finset.mem_Ico.mp ha with ⟨ha1, hao⟩
      apply congrArg (fun x => (o - 1).choose (a - 1) * x)
      apply Finset.sum_congr rfl
      intro b hb
      have hbs : b ≤ s := by have := Finset.mem_range.mp hb; omega
      apply congrArg (fun x => s.choose b * x)
      apply Finset.sum_congr rfl
      intro l hl
      have hld : l ≤ d := by have := Finset.mem_range.mp hl; omega
      apply congrArg (fun x => d.choose l * x)
      apply Finset.sum_congr rfl
      intro r hr
      have hrl : r ≤ d - l := by have := Finset.mem_range.mp hr; omega
      apply congrArg (fun x => (d - l).choose r * x)
      rw [ih a (b + (d - l - r)) l (by omega),
        ih (o - a) (s - b + (d - l - r)) r (by omega)]

/-- The arithmetic reference evaluator agrees with the independently enumerated
normal-core count for every profile, at every sufficiently large fuel value. -/
theorem scalarDP_eq_scalarCount (fuel o s d : ℕ)
    (hfuel : 2 * o + s + 2 * d ≤ fuel) :
    scalarDP fuel o s d = scalarCount o s d := by
  exact scalarDP_eq_of_recurrence scalarCount scalarCount_zero scalarCount_recurrence
    fuel o s d hfuel

/-- Count networks using only integer parameters and arithmetic operations.
The selected fuel is sufficient whenever `k ≤ n`; the binomial coefficient
annuls the out-of-range case. -/
def scalarNetworkCount (n k : ℕ) : ℕ :=
  n.choose k * scalarDP (2 * n) (n - k) 0 k

/-- Exact all-parameter counting by the three-integer reference evaluator.
The right-hand side is an independent finite set cardinality. -/
theorem scalarNetworkCount_correct (n k : ℕ) :
    scalarNetworkCount n k = networkCount (Finset.range n) k := by
  rw [networkCount_eq_choose_mul]
  simp only [Finset.card_range, scalarNetworkCount]
  by_cases hk : k ≤ n
  · rw [scalarDP_eq_scalarCount _ _ _ _ (by omega)]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

end OneComponentNormal.Core
