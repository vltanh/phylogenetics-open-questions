module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

@[expose] public section
namespace NetworkRankings
open Finset

/-- All required oracle moduli lie in a quadratic interval. -/
def primeCap (n : ℕ) := (8*(n+2))^2
def moduli (n : ℕ) : Finset ℕ :=
  ((range (primeCap n+1)).filter Nat.Prime) \ range (n+2)

theorem mem_moduli {p n : ℕ} : p ∈ moduli n ↔ n+1 < p ∧ p≤primeCap n ∧ p.Prime := by
  by_cases hp : p.Prime <;> simp [moduli,hp]; omega

/-- Chebyshev's explicit inequality gives more than n usable primes. -/
theorem prime_supply (n : ℕ) : n+2 ≤ (moduli n).card := by
  let t : ℕ := 8*(n+2)
  have lower : 2*(n+2) ≤ Nat.primeCounting (t^2) := by
    have tpos : 2≤t := by dsimp [t]; omega
    have four : 4 ≤ t^2 := by nlinarith
    have big := Chebyshev.pi_ge_of_four_le four
    have ratio : (2:ℝ)*(n+2) ≤ ((t^2:ℕ):ℝ)*Real.log 2/Real.log (t^2:ℕ) := by
      have g : (1:ℝ) < (t^2:ℕ) := by exact_mod_cast (show 1<t^2 by omega)
      apply (le_div_iff₀ (Real.log_pos g)).2
      push_cast
      rw [Real.log_pow]
      have half : (1:ℝ)/2 ≤ Real.log 2 := by
        have hl := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
        norm_num at hl ⊢
        linarith
      have logt := Real.log_le_sub_one_of_pos (show 0<(t:ℝ) by positivity)
      have v : (t:ℝ)=8*((n:ℝ)+2) := by dsimp [t]; push_cast; ring
      have A := mul_le_mul_of_nonneg_left logt (show 0≤4*((n:ℝ)+2) by positivity)
      have B := mul_le_mul_of_nonneg_left half (sq_nonneg (t:ℝ))
      rw [v] at A B ⊢
      norm_num1
      nlinarith only [A,B,Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast ratio.trans big
  have cut := Finset.card_le_card (s:=((range (primeCap n+1)).filter Nat.Prime))
    (t:=(moduli n)∪range (n+2)) (by
      intro p hp
      by_cases small : p ∈ range (n+2)
      · exact mem_union_right _ small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,small⟩))
  have total := Finset.card_union_le (moduli n) (range (n+2))
  simp only [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range] at lower
  change 2*(n+2) ≤ ((range (primeCap n+1)).filter Nat.Prime).card at lower
  simp only [card_range] at total
  omega

theorem modulus_product (n : ℕ) :
    n.factorial < ∏ p ∈ moduli n, p := by
  have group : (n+2)^(moduli n).card ≤ ∏ p ∈ moduli n, p := by
    calc
      _ = ∏ _p ∈ moduli n, (n+2) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun p hp => by have := (mem_moduli.mp hp).1; omega)
  calc
    n.factorial ≤ n^n := n.factorial_le_pow
    _ ≤ (n+2)^n := Nat.pow_le_pow_left (by omega) _
    _ < (n+2)^(moduli n).card := Nat.pow_lt_pow_right (by omega) (by have := prime_supply n; omega)
    _ ≤ _ := group

private theorem combine (s : Finset ℕ) {a b : ℕ}
    (pr : ∀ p∈s, Nat.Prime p) (hs : ∀ p∈s, a≡b [MOD p]) :
    a ≡ b [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert p s fresh ih =>
    rw [Finset.prod_insert fresh]
    have pp := pr p (mem_insert_self ..)
    have co : p.Coprime (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes pp (pr q (mem_insert_of_mem hq))).2 (by rintro rfl; exact fresh hq)
    exact (Nat.modEq_and_modEq_iff_modEq_mul co).1
      ⟨hs p (mem_insert_self ..),ih (fun q hq => pr q (mem_insert_of_mem hq))
        (fun q hq => hs q (mem_insert_of_mem hq))⟩

/-- An extension count is at most n!. It is uniquely determined by its
residues at these polynomially bounded primes, including at n=0. -/
theorem recover {n a b : ℕ} (ha : a≤n.factorial) (hb : b≤n.factorial)
    (same : ∀ p, n < p → p≤primeCap n → Nat.Prime p → a%p=b%p) : a=b := by
  have together := combine (moduli n) (a:=a) (b:=b) (fun _ h => (mem_moduli.mp h).2.2)
    (fun p h => same p (by have := (mem_moduli.mp h).1; omega)
      (mem_moduli.mp h).2.1 (mem_moduli.mp h).2.2)
  exact Nat.ModEq.eq_of_lt_of_lt together (ha.trans_lt (modulus_product n)) (hb.trans_lt (modulus_product n))

theorem modulus_ne_zero (n : ℕ) : ∀ p∈moduli n, p≠0 :=
  fun _ h => (mem_moduli.mp h).2.2.ne_zero

theorem moduli_coprime (n : ℕ) :
    Set.Pairwise (moduli n : Set ℕ) (fun p q => p.Coprime q) :=
  fun _ hp _ hq h => (Nat.coprime_primes (mem_moduli.mp hp).2.2 (mem_moduli.mp hq).2.2).2 h

/-- The least nonnegative reconstructed value from all the oracle counts. -/
def reconstruct (n : ℕ) (oracle : ℕ → ℕ) : ℕ :=
  (Nat.chineseRemainderOfFinset oracle id (moduli n) (modulus_ne_zero n) (moduli_coprime n)).val

theorem reconstruct_correct {n z : ℕ} (bounded : z≤n.factorial) (oracle : ℕ → ℕ)
    (correct : ∀ p∈moduli n, z≡oracle p [MOD p]) : reconstruct n oracle=z := by
  let out := Nat.chineseRemainderOfFinset oracle id (moduli n) (modulus_ne_zero n) (moduli_coprime n)
  have h := combine (moduli n) (a:=out.val) (b:=z) (fun _ hp => (mem_moduli.mp hp).2.2)
    (fun p hp => (out.property p hp).trans (correct p hp).symm)
  exact h.eq_of_lt_of_lt (Nat.chineseRemainderOfFinset_lt_prod oracle id
    (modulus_ne_zero n) (moduli_coprime n)) (bounded.trans_lt (modulus_product n))

end NetworkRankings
