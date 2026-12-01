import Padding.Defs
import Padding.Scalar

noncomputable section

namespace Padding

/- The finite tables are checked against the actual edge-flip process. -/
theorem event_correct : ∀ (T : Topology) (χ : Character) (c : Mask),
    c ∈ event T χ ↔ Accepts T χ c := by decide

theorem atom_nonneg (p : Params) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (c : Mask) :
    0 ≤ atom p c := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

theorem valid_unit {p : Params} (hp : valid p) : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
  intro i
  exact ⟨(hp i).1, by linarith [(hp i).2]⟩

theorem expect_mono (p : Params) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f g : Mask → ℝ} (h : ∀ c, f c ≤ g c) : expect p f ≤ expect p g := by
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_right (h c) (atom_nonneg p hp c)

theorem expect_add (p : Params) (f g : Mask → ℝ) :
    expect p (fun c => f c + g c) = expect p f + expect p g := by
  simp [expect, add_mul, Finset.sum_add_distrib]

theorem expect_sub (p : Params) (f g : Mask → ℝ) :
    expect p (fun c => f c - g c) = expect p f - expect p g := by
  simp [expect, sub_mul, Finset.sum_sub_distrib]

theorem expect_one (p : Params) : expect p (fun _ => 1) = 1 := by
  norm_num [expect, atom, bit, Nat.testBit, Fin.sum_univ_succ, Fin.prod_univ_succ]
  <;> ring

theorem expect_zero (p : Params) : expect p (fun _ => 0) = 0 := by simp [expect]

theorem expect_bit (p : Params) (i : Fin 5) :
    expect p (fun c => if bit c i then 1 else 0) = p i := by
  fin_cases i <;>
    norm_num [expect, atom, bit, Nat.testBit, Fin.sum_univ_succ, Fin.prod_univ_succ]
    <;> ring

private theorem mutations_explicit : ∀ c : Mask, mutations c =
    (if bit c 0 then 1 else 0) + (if bit c 1 then 1 else 0) +
      (if bit c 2 then 1 else 0) + (if bit c 3 then 1 else 0) +
      (if bit c 4 then 1 else 0) := by decide

theorem expect_count (p : Params) : expect p (fun c => (mutations c : ℝ)) = total p := by
  norm_num [expect, mutations_explicit, total, atom, bit, Nat.testBit,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  <;> ring

theorem expect_second (p : Params) :
    expect p (fun c => (mutations c : ℝ) * ((mutations c : ℝ) - 1)) =
      total p ^ 2 - ∑ i : Fin 5, p i ^ 2 := by
  norm_num [expect, mutations_explicit, total, atom, bit, Nat.testBit,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  <;> ring

theorem site_bounds (T : Topology) (χ : Character) (p : Params) (hp : valid p) :
    0 ≤ site T χ p ∧ site T χ p ≤ 1 := by
  have hlo := expect_mono p (valid_unit hp) (f := fun _ => 0)
    (g := fun c => if c ∈ event T χ then 1 else 0) (by intro c; split_ifs <;> norm_num)
  have hhi := expect_mono p (valid_unit hp)
    (f := fun c => if c ∈ event T χ then 1 else 0) (g := fun _ => 1)
    (by intro c; split_ifs <;> norm_num)
  simpa only [expect_zero, expect_one, site] using And.intro hlo hhi

theorem total_nonneg (p : Params) (hp : valid p) : 0 ≤ total p :=
  Finset.sum_nonneg fun i _ => (hp i).1

theorem edge_le_total (p : Params) (hp : valid p) (i : Fin 5) : p i ≤ total p := by
  exact Finset.single_le_sum (fun j _ => (hp j).1) (Finset.mem_univ i)

theorem constant_small_bound (p : Params) (hp : valid p) :
    site .t1 .zero p ≤ 1 - total p + total p ^ 2 := by
  have hcover : ∀ c : Mask, (if c ∈ event .t1 .zero then (1 : ℝ) else 0) ≤
      1 - (mutations c : ℝ) + (mutations c : ℝ) * ((mutations c : ℝ) - 1) := by
    intro c
    fin_cases c <;> norm_num [event, mutations_explicit, bit, Nat.testBit, Fin.sum_univ_succ]
  have h := expect_mono p (valid_unit hp) hcover
  rw [expect_add, expect_sub, expect_one, expect_count, expect_second] at h
  have hs : 0 ≤ ∑ i : Fin 5, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change site .t1 .zero p ≤ _ at h
  linarith

private def singleEdge : Character → Fin 5
  | .f => 4
  | .s1 => 0
  | _ => 1

theorem single_site_bound (χ : Character) (hχ : χ = .f ∨ χ = .s1 ∨ χ = .s2)
    (p : Params) (hp : valid p) :
    site .t1 χ p ≤ p (singleEdge χ) + total p ^ 2 := by
  have hcover : ∀ c : Mask, (if c ∈ event .t1 χ then (1 : ℝ) else 0) ≤
      (if bit c (singleEdge χ) then 1 else 0) +
        (mutations c : ℝ) * ((mutations c : ℝ) - 1) := by
    rcases hχ with rfl | rfl | rfl <;> intro c <;> fin_cases c <;>
      norm_num [event, mutations_explicit, singleEdge, bit, Nat.testBit, Fin.sum_univ_succ]
  have h := expect_mono p (valid_unit hp) hcover
  rw [expect_add, expect_bit, expect_second] at h
  have hs : 0 ≤ ∑ i : Fin 5, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change site .t1 χ p ≤ _ at h
  linarith

theorem incompatible_bound (p : Params) (hp : valid p) :
    site .t1 .g p ≤ p 0 * p 2 + p 1 * p 3 + p 4 * (p 0 * p 3 + p 1 * p 2) := by
  let w : Mask → ℝ := fun c =>
    (if bit c 0 && bit c 2 then 1 else 0) +
    (if bit c 1 && bit c 3 then 1 else 0) +
    (if bit c 4 && bit c 0 && bit c 3 then 1 else 0) +
    (if bit c 4 && bit c 1 && bit c 2 then 1 else 0)
  have hcover : ∀ c : Mask, (if c ∈ event .t1 .g then (1 : ℝ) else 0) ≤ w c := by
    intro c
    fin_cases c <;> norm_num [w, event, bit, Nat.testBit]
  have h := expect_mono p (valid_unit hp) hcover
  have hw : expect p w =
      p 0 * p 2 + p 1 * p 3 + p 4 * (p 0 * p 3 + p 1 * p 2) := by
    norm_num [w, expect, atom, bit, Nat.testBit, Fin.sum_univ_succ, Fin.prod_univ_succ]
    <;> ring
  simpa only [site, hw] using h

/- Bernstein coefficients of 1 - total/5 - constant probability on [0,1/2]^5.
   Their nonnegativity is a finite, exact rational certificate. -/
private def lossCoefficients : Mask → ℝ :=
  ![0, 2/5, 2/5, 11/20, 2/5, 11/20, 11/20, 23/40,
    2/5, 11/20, 11/20, 23/40, 11/20, 23/40, 23/40, 19/40,
    2/5, 11/20, 11/20, 9/20, 11/20, 23/40, 23/40, 19/40,
    11/20, 23/40, 23/40, 19/40, 9/20, 19/40, 19/40, 3/8]

theorem constant_global_bound (p : Params) (hp : valid p) :
    site .t1 .zero p ≤ 1 - total p / 5 := by
  have hs : ∀ i, 0 ≤ 2 * p i ∧ 2 * p i ≤ 1 := by
    intro i
    constructor <;> linarith [(hp i).1, (hp i).2]
  have hc : ∀ c : Mask, 0 ≤ lossCoefficients c := by
    intro c
    fin_cases c <;> norm_num [lossCoefficients]
  have h := expect_mono (fun i => 2 * p i) hs hc
  rw [expect_zero] at h
  have hid : expect (fun i => 2 * p i) lossCoefficients =
      1 - total p / 5 - site .t1 .zero p := by
    norm_num [expect, total, site, event, atom, bit, Nat.testBit, lossCoefficients,
      Fin.sum_univ_succ, Fin.prod_univ_succ]
    <;> ring
  rw [hid] at h
  linarith

theorem parsimony_values (m N : ℕ) :
    parsimony .t1 m N = 5*m+1 ∧ parsimony .t2 m N = 5*m+2 ∧
      parsimony .t3 m N = 6*m+2 := by
  have hz : ∀ T : Topology, score T .zero = 0 := by decide
  have h1f : score .t1 .f = 1 := by decide
  have h1g : score .t1 .g = 2 := by decide
  have h1s1 : score .t1 .s1 = 1 := by decide
  have h1s2 : score .t1 .s2 = 1 := by decide
  have h2f : score .t2 .f = 2 := by decide
  have h2g : score .t2 .g = 1 := by decide
  have h2s1 : score .t2 .s1 = 1 := by decide
  have h2s2 : score .t2 .s2 = 1 := by decide
  have h3f : score .t3 .f = 2 := by decide
  have h3g : score .t3 .g = 2 := by decide
  have h3s1 : score .t3 .s1 = 1 := by decide
  have h3s2 : score .t3 .s2 = 1 := by decide
  simp only [parsimony, hz, h1f, h1g, h1s1, h1s2, h2f, h2g, h2s1, h2s2,
    h3f, h3g, h3s1, h3s2]
  omega

theorem unique_parsimony (m N : ℕ) (T : Topology) (hT : T ≠ .t1) :
    parsimony .t1 m N < parsimony T m N := by
  have h := parsimony_values m N
  cases T <;> simp_all <;> omega

theorem witness_valid (m N : ℕ) (hN : 0 < N)
    (h : (m : ℝ) / N ≤ 1 / 4) : valid (witnessParams m N) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : 0 ≤ (m : ℝ) / N := by positivity
  intro i
  fin_cases i <;> simp [witnessParams, mul_div_assoc] <;> constructor <;> nlinarith

theorem witness_likelihood (m N : ℕ) :
    likelihood .t2 m N (witnessParams m N) = lowerWitness m N := by
  have h0 : site .t2 .zero (witnessParams m N) =
      (1 - 2 * (m : ℝ) / N)^2 * (1 - (m : ℝ) / N) := by
    norm_num [site, expect, event, atom, bit, Nat.testBit, witnessParams,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
  have hf : site .t2 .f (witnessParams m N) =
      4 * ((m : ℝ) / N)^2 * (1 - (m : ℝ) / N) := by
    norm_num [site, expect, event, atom, bit, Nat.testBit, witnessParams,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
  have hg : site .t2 .g (witnessParams m N) =
      ((m : ℝ) / N) * (1 - 2 * (m : ℝ) / N)^2 := by
    norm_num [site, expect, event, atom, bit, Nat.testBit, witnessParams,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
  have hs1 : site .t2 .s1 (witnessParams m N) =
      2 * ((m : ℝ) / N) * (1 - 2 * (m : ℝ) / N) * (1 - (m : ℝ) / N) := by
    norm_num [site, expect, event, atom, bit, Nat.testBit, witnessParams,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
  have hs2 : site .t2 .s2 (witnessParams m N) =
      2 * ((m : ℝ) / N) * (1 - 2 * (m : ℝ) / N) * (1 - (m : ℝ) / N) := by
    norm_num [site, expect, event, atom, bit, Nat.testBit, witnessParams,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
  rw [likelihood, h0, hf, hg, hs1, hs2]
  unfold lowerWitness
  have h16 : (16 : ℝ)^m = (4 : ℝ)^m*(2 : ℝ)^m*(2 : ℝ)^m := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have he1 : 5*m+2 = m+m+m+m+m+2 := by omega
  have he2 : 2*N+4*m = N+N+m+m+m+m := by omega
  have he3 : N+3*m+1 = N+m+m+m+1 := by omega
  rw [h16, he1, he2, he3]
  simp only [mul_pow, pow_add, pow_succ, pow_zero, one_mul, mul_one]
  ring

end Padding
