module
public import EwensEntropy.Tests
public import EwensEntropy.States
public section
namespace EwensEntropyChallenge
open EwensEntropy

/-- Result 1. -/
theorem entropy_key {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    entropy n xs = Real.log n - Real.log (key xs)/n := by
  exact EwensEntropy.entropy_key hn hx

/-- Result 1. -/
theorem key_tail {k n : ℕ} {xs ys : List ℕ} (hn : 0<n)
    (hx : xs ∈ counts k n) (hy : ys ∈ counts k n) :
    entropy n ys ≤ entropy n xs ↔ key xs ≤ key ys := by
  exact EwensEntropy.key_tail hn hx hy

/-- Result 2. -/
theorem exact_normalizer (k n : ℕ) : normalizer k n = total k n := by
  exact EwensEntropy.exact_normalizer k n

/-- Result 2. -/
theorem total_pos {k n : ℕ} (hk : 0<k) (hle : k≤n) : 0 < total k n := by
  exact EwensEntropy.total_pos hk hle

/-- Result 3. -/
theorem exact_mass {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n ys = entropy n xs) = atom k n (key xs)/normalizer k n := by
  exact EwensEntropy.exact_mass hn hx

/-- Result 3. -/
theorem upper_tail {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n xs ≤ entropy n ys) = cumulative k n (key xs)/normalizer k n := by
  exact EwensEntropy.upper_tail hn hx

/-- Result 3. -/
theorem lower_tail {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n ys ≤ entropy n xs) =
      (normalizer k n-cumulative k n (key xs-1))/normalizer k n := by
  exact EwensEntropy.lower_tail hn hx

/-- Result 4. -/
theorem tail_valid (k n : ℕ) (hk : 0<k) (hkn : k≤n) (score : List ℕ → ℝ)
    (level : ℚ) (hlevel : 0≤level) :
    probability k n (fun xs => probability k n (fun ys => score ys ≤ score xs) ≤ level) ≤ level := by
  exact EwensEntropy.tail_valid k n hk hkn score level hlevel

/-- Result 5. -/
theorem collision :
    key [2,2,2,2,2,6] = 47775744 ∧ key [1,1,3,3,4,4] = 47775744 ∧
    entropy 16 [2,2,2,2,2,6] = entropy 16 [1,1,3,3,4,4] := by
  exact EwensEntropy.collision

/-- Result 6. -/
theorem quotient_budget (h : ℕ) : ∃ S : Finset ℕ, S.card ≤ 2*Nat.sqrt h+1 ∧
    ∀ factors : List ℕ, factors.foldl Nat.div h ∈ S := by
  exact EwensEntropy.quotient_budget h

end EwensEntropyChallenge
