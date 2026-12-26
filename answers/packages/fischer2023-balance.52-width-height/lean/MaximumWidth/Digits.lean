module

public import MaximumWidth.Defs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Positivity

@[expose] public section
namespace MaximumWidth

theorem weight_zero : weight 0 = 0 := by simp [weight]
theorem weight_one : weight 1 = 1 := by decide +kernel

theorem weight_bound (a : ℕ) : weight a ≤ a := Nat.digit_sum_le 2 a

/-- Legendre's identity and the fact that a binomial coefficient is integral. -/
theorem weight_subadd (a b : ℕ) : weight (a + b) ≤ weight a + weight b := by
  have fa (n : ℕ) : n.factorial.factorization 2 = n - weight n := by
    simpa [weight] using (Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two)
  have dvd := Nat.factorial_mul_factorial_dvd_factorial_add a b
  have order := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero)
    (a + b).factorial_ne_zero).mpr dvd
  have key := Finsupp.le_def.mp order 2
  rw [Nat.factorization_mul a.factorial_ne_zero b.factorial_ne_zero, Finsupp.add_apply,
    fa, fa, fa] at key
  have wa := weight_bound a
  have wb := weight_bound b
  have wab := weight_bound (a + b)
  omega

theorem weight_leading (k r : ℕ) (small : r < 2^k) : weight (2^k+r) = weight r + 1 := by
  let packed := Nat.digitsAppend 2 k r
  have len : packed.length = k := Nat.length_digitsAppend (by decide) _ small
  have val : Nat.ofDigits 2 packed = r := by
    exact (Nat.setInvOn_digitsAppend_ofDigits (by decide) k).2 small
  have elems : ∀ d ∈ packed, d < 2 := fun d hd => Nat.lt_of_mem_digitsAppend (by decide) k d hd
  have exp : Nat.ofDigits 2 (packed ++ [1]) = 2^k+r := by
    rw [Nat.ofDigits_append, val, len, Nat.ofDigits_singleton, Nat.mul_one, Nat.add_comm]
  rw [← exp]
  unfold weight
  rw [Nat.digits_ofDigits 2 (by decide) (packed ++ [1]) (by
    intro d hd
    rcases List.mem_append.mp hd with mem | one
    · exact elems d mem
    · have he : d=1 := List.mem_singleton.mp one
      omega) (by simp)]
  rw [List.sum_append]
  change packed.sum + 1 = _
  rw [show packed.sum = (Nat.digits 2 r).sum from Nat.digitsAppend_sum_eq_digits_sum 2 k r]

theorem weight_power (k : ℕ) : weight (2^k) = 1 := by
  simpa [weight_zero] using weight_leading k 0 (Nat.two_pow_pos k)

theorem weight_complement (k m : ℕ) (small : m < 2^k) :
    weight (2^k - 1 - m) + weight m = k := by
  induction k generalizing m with
  | zero =>
    have zero : m=0 := by simpa using small
    subst m
    simp [weight_zero]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two] at small ⊢
    by_cases first : m < 2^k
    · rw [show 2^k + 2^k - 1 - m = 2^k + (2^k - 1 - m) by omega,
        weight_leading _ _ (by omega)]
      have prev := ih m first
      omega
    · let r := m - 2^k
      have hr : r < 2^k := by dsimp [r]; omega
      have mRewrite : m = 2^k+r := by dsimp [r]; omega
      have comp : 2^k + 2^k - 1 - m = 2^k-1-r := by dsimp [r]; omega
      have wm : weight m = weight r+1 := by rw [mRewrite, weight_leading _ _ hr]
      rw [comp, wm]
      have prev := ih r hr
      omega

theorem bitCost_leading (k r : ℕ) (small : r < 2^k) :
    bitCost (2^k+r) = (2^(k+1)-1)+bitCost r := by
  have wr := weight_bound r
  have pos := Nat.two_pow_pos k
  simp only [bitCost, weight_leading _ _ small, pow_succ, Nat.mul_two]
  omega

/-- The greedy decoded integer is the largest order below the bit ceiling
    whose Mersenne weight meets the budget. -/
theorem greedy_correct (k b : ℕ) :
    greedy k b < 2^k ∧ bitCost (greedy k b) ≤ b ∧
      ∀ m < 2^k, bitCost m ≤ b → m ≤ greedy k b := by
  induction k generalizing b with
  | zero =>
    refine ⟨by simp [greedy], ?_, ?_⟩
    · simp [greedy, bitCost, weight_zero]
    · intro m small _
      simp at small
      simp [small, greedy]
  | succ k ih =>
    let edge : ℕ := 2^(k+1)-1
    have cap : 2^(k+1) = 2^k+2^k := by rw [pow_succ, Nat.mul_two]
    change (if edge ≤ b then 2^k + greedy k (b-edge) else greedy k b) < 2^(k+1) ∧
      bitCost (if edge ≤ b then 2^k + greedy k (b-edge) else greedy k b) ≤ b ∧
      ∀ m < 2^(k+1), bitCost m ≤ b →
        m ≤ (if edge ≤ b then 2^k + greedy k (b-edge) else greedy k b)
    by_cases fit : edge ≤ b
    · rw [ite_eq_left fit]
      obtain ⟨fits, cost, optimal⟩ := ih (b-edge)
      refine ⟨by omega, ?_, ?_⟩
      · rw [bitCost_leading _ _ fits]
        change edge + bitCost (greedy k (b-edge)) ≤ b
        omega
      · intro m small budget
        by_cases low : m < 2^k
        · omega
        · have mr : m = 2^k+(m-2^k) := by omega
          have rem : m-2^k < 2^k := by omega
          have same : bitCost m = edge + bitCost (m-2^k) :=
            (congrArg bitCost mr).trans (bitCost_leading _ _ rem)
          have hi := optimal (m-2^k) rem (by omega)
          omega
    · rw [ite_eq_right fit]
      obtain ⟨fits, cost, optimal⟩ := ih b
      refine ⟨by omega, cost, ?_⟩
      intro m small budget
      apply optimal m _ budget
      by_contra! high
      have mr : m = 2^k+(m-2^k) := by omega
      have rem : m-2^k < 2^k := by omega
      have same : bitCost m = edge + bitCost (m-2^k) :=
        (congrArg bitCost mr).trans (bitCost_leading _ _ rem)
      omega

end MaximumWidth
