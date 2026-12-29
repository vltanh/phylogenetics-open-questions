module

public import BetaFringes.Defs

@[expose] public noncomputable section

namespace BetaFringes

private theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | fork l r ihl ihr => exact Nat.add_pos_left ihl _

private theorem mCount_eq_zero_of_lt (k : ℕ) (t : Tree) (h : leaves t < k) :
    mCount k t = 0 := by
  induction t with
  | leaf =>
    change 1 < k at h
    simp [mCount, show k ≠ 1 by omega]
  | fork l r ihl ihr =>
    change leaves l + leaves r < k at h
    simp [mCount, ihl (by omega), ihr (by omega), show leaves l + leaves r ≠ k by omega]

/-- Complete clades of a fixed size use disjoint leaves. -/
theorem clade_count_bound (k : ℕ) (t : Tree) : k * mCount k t ≤ leaves t := by
  induction t with
  | leaf =>
    by_cases h : k = 1 <;> simp [leaves, mCount, h]
  | fork l r ihl ihr =>
    have hl := leaves_pos l
    have hr := leaves_pos r
    by_cases h : leaves l + leaves r = k
    · simp [mCount, leaves, h, mCount_eq_zero_of_lt k l (by omega),
        mCount_eq_zero_of_lt k r (by omega)]
    · simpa [mCount, leaves, h, Nat.mul_add] using Nat.add_le_add ihl ihr

/-- Balanced four-leaf clades are included among the four-leaf clades. -/
theorem balanced_count_bound (t : Tree) : balancedFour t ≤ mCount 4 t := by
  induction t with
  | leaf => simp [balancedFour, mCount]
  | fork l r ihl ihr =>
    simp only [balancedFour, mCount]
    split
    · rename_i h
      obtain ⟨hl, hr⟩ := h
      simp [hl, hr]
      omega
    · simp only [Nat.add_zero]
      omega

/-- The probability of the balanced four-leaf tree under Aldous beta splitting. -/
theorem splitFour (b : ℝ) (hb : -2 < b) : qBeta b 4 2 = p b := by
  have h₁ : b + 2 ≠ 0 := by linarith
  have h₂ : 7 * b + 18 ≠ 0 := by linarith
  simp [qBeta, a, p, Finset.prod_range_succ, Finset.sum_range_succ]
  field_simp
  ring

/-- The balanced-quartet probability lies in the estimator's inversion domain. -/
theorem probability_and_inverse (b : ℝ) (hb : -2 < b) :
    0 < p b ∧ p b < 3 / 7 ∧ invP (p b) = b := by
  have hd : 0 < 7 * b + 18 := by linarith
  have hi : 3 - 7 * p b ≠ 0 := by
    unfold p
    intro h
    field_simp [ne_of_gt hd] at h
    linarith
  refine ⟨div_pos (by linarith) hd, ?_, ?_⟩
  · unfold p
    rw [div_lt_div_iff₀ hd (by norm_num : (0:ℝ) < 7)]
    linarith
  · have hp : p b * (7 * b + 18) = 3 * b + 6 := by
      exact div_mul_cancel₀ _ (ne_of_gt hd)
    unfold invP
    apply (div_eq_iff hi).2
    linear_combination hp

private theorem weight_pos (b : ℝ) (hb : -2 < b) (i : ℕ) : 0 < a b i := by
  unfold a
  apply Finset.prod_pos
  intro k _
  apply div_pos
  · have hk : (0 : ℝ) ≤ k := by positivity
    linarith
  · positivity

/-- The split probabilities are positive and have total mass one at each size. -/
theorem proper_beta (b : ℝ) (hb : -2 < b) : proper (qBeta b) := by
  intro s hs
  have hd : 0 < ∑ j ∈ Finset.range (s - 1), a b (j + 1) * a b (s - j - 1) := by
    apply Finset.sum_pos
    · intro j _
      exact mul_pos (weight_pos b hb _) (weight_pos b hb _)
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  constructor
  · intro i _ _
    exact div_pos (mul_pos (weight_pos b hb _) (weight_pos b hb _)) hd
  · unfold qBeta
    simp only [Nat.sub_add_eq, ← Finset.sum_div, div_self (ne_of_gt hd)]

/-- Averaging conditional coverage bounds with the law of the trial count preserves coverage. -/
theorem coverage_average (sizes : Finset ℕ) (mass coverage : ℕ → ℝ) (c : ℝ)
    (hm : ∀ m ∈ sizes, 0 ≤ mass m) (ht : ∑ m ∈ sizes, mass m = 1)
    (hc : ∀ m ∈ sizes, c ≤ coverage m) :
    c ≤ ∑ m ∈ sizes, mass m * coverage m := by
  calc
    c = ∑ m ∈ sizes, mass m * c := by rw [← Finset.sum_mul, ht, one_mul]
    _ ≤ ∑ m ∈ sizes, mass m * coverage m :=
      Finset.sum_le_sum fun m h => mul_le_mul_of_nonneg_left (hc m h) (hm m h)

namespace OpenGoals

def ConditionalBinomial : Prop :=
  ∀ (q : Rule) (_ : proper q) (n m k : ℕ) (_ : 0<n) (_ : k ≤ m),
    prob q n (fun t => mCount 4 t=m ∧ balancedFour t=k) =
    prob q n (fun t => mCount 4 t=m) * (m.choose k : ℝ)*(q 4 2)^k*(1-q 4 2)^(m-k)

def Abundance : Prop :=
  ∀ (q : Rule) (_ : proper q) (_ : moderate q) (k : ℕ) (_ : 2 ≤ k),
    linearOften q k ∧ ∀ t, k * mCount k t ≤ leaves t

def AllBeta : Prop :=
  ∀ (b : ℝ) (_ : -2 < b),
    proper (qBeta b) ∧ moderate (qBeta b)

def Consistent : Prop :=
  ∀ (b : ℝ) (_ : -2 < b) (eps : ℝ) (_ : 0 < eps),
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t => eps < |estimate t-b|))
      Filter.atTop (nhds 0)

def Gaussian : Prop :=
  ∀ (b : ℝ) (_ : -2 < b) (x : ℝ),
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t =>
      Real.sqrt (mCount 4 t) * (estimate t-b) / sigma b ≤ x)) Filter.atTop (nhds (gaussCDF x))

def SubFamilyBalance : Prop :=
  ∀ (lam eta : ℝ) (_ : 0≤lam) (_ : 0≤eta) (_ : eta<1),
    Balance (J lam eta)

def FiniteMean : Prop :=
  ∀ (q : Rule) (_ : proper q) (s : ℕ) (_ : 2 ≤ s) (lam eta : ℝ),
    ev q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i * conditionalMean q lam eta s i

def FiniteVariance : Prop :=
  ∀ (q : Rule) (_ : proper q) (s : ℕ) (_ : 2 ≤ s) (lam eta : ℝ),
    variance q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i *
    (variance q i (J lam eta) + variance q (s-i) (J lam eta) +
    (conditionalMean q lam eta s i - ev q s (J lam eta))^2)

def ConfidenceTransfer : Prop :=
  ∀ (b eps : ℝ) (_ : -2 < b) (_ : 0≤eps) (n : ℕ) (_ : 0<n)
    (accept : ℕ → ℕ → ℝ → Prop) [∀ m j x, Decidable (accept m j x)]
    (_ : ∀ m : ℕ, 1-eps ≤ ∑ j ∈ (Finset.range (m+1)).filter (fun j => accept m j (p b)),
      (m.choose j : ℝ)*(p b)^j*(1-p b)^(m-j)),
    1-eps ≤ prob (qBeta b) n (fun t => accept (mCount 4 t) (balancedFour t) (p b))

end OpenGoals

end BetaFringes
