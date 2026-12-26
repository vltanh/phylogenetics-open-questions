module
public import DependentQuartets.FiniteLaw
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

def binomialMass (n : ℕ) (q : ℝ) (i : ℕ) := (n.choose i:ℝ)*q^i*(1-q)^(n-i)

theorem binomial_sum (n : ℕ) (q : ℝ) :
    (∑ i ∈ Finset.range (n+1), binomialMass n q i) = 1 := by
  have h := (add_pow q (1-q) n).symm
  simpa [binomialMass,mul_comm,mul_left_comm,mul_assoc] using h

theorem binomial_mean (n : ℕ) (q : ℝ) :
    (∑ i ∈ Finset.range (n+1), binomialMass n q i*(i:ℝ)) = n*q := by
  cases n with
  | zero => simp [binomialMass]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,add_zero]
    calc
      _ = ((n+1:ℕ):ℝ)*q*(∑ i ∈ Finset.range (n+1), binomialMass n q i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have chooseEq : (((n+1).choose (i+1):ℕ):ℝ)*((i+1:ℕ):ℝ) =
            ((n+1:ℕ):ℝ)*(n.choose i:ℝ) := by exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
        dsimp [binomialMass]
        rw [Nat.succ_sub_succ_eq_sub,pow_succ]
        calc
          _ = ((((n+1).choose (i+1):ℕ):ℝ)*((i+1:ℕ):ℝ))*q*q^i*(1-q)^(n-i) := by ring
          _ = _ := by rw [chooseEq]; ring
      _ = _ := by rw [binomial_sum]; simp

def binomialDistribution (B : Block) : Law (Fin (B.b+1)) where
  mass i := binMass B i
  nonneg i := by
    dsimp [binMass]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg B.pos _))
      (pow_nonneg (sub_nonneg.mpr B.atMostOne) _)
  normalized := by
    rw [Fin.sum_univ_eq_sum_range]
    exact binomial_sum B.b B.q

theorem binomialDistribution_mean (B : Block) :
    (∑ d : Fin (B.b+1), (binomialDistribution B).mass d*(d.val:ℝ)) = B.b*B.q := by
  change (∑ d : Fin (B.b+1), binomialMass B.b B.q d*(d.val:ℝ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => binomialMass B.b B.q i*(i:ℝ)) (B.b+1)]
  exact binomial_mean B.b B.q

theorem binomial_average (B : Block) (f : ℕ → ℝ) :
    (∑ i : Fin (B.b+1), (binomialDistribution B).mass i*f i) =
      ∑ i ∈ Finset.range (B.b+1), binMass B i*f i :=
  Fin.sum_univ_eq_sum_range (fun i => binMass B i*f i) (B.b+1)

end DependentQuartets
