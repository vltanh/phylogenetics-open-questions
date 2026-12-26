import Mathlib

namespace IndelSpectraChallenge


/- Source module: Defs. -/
noncomputable section
open scoped BigOperators

/-- Mass of a finite set under a real nonnegative weight function. -/
def mass {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ) : ℝ := ∑ x ∈ s, p x

/-- A finite mixture of conditional point masses. -/
def mixtureMass {Ω : Type*} (s : Finset Ω) (p k : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, p x * k x

/-- The exact fair-binomial point probability. -/
def fairBinomial (n k : ℕ) : ℝ := (n.choose k : ℝ) / (2 : ℝ)^n

/-- Distance from the lower mode after reflecting a binomial coordinate upward. -/
def binomialRadius (n r : ℕ) : ℕ := max r (n-r) - n/2

/-- Explicit loss in the central-binomial exponential lower bound. -/
def binomialPenalty (n r : ℕ) : ℝ :=
  4*(binomialRadius n r : ℝ)*((binomialRadius n r : ℝ)+1)/(n : ℝ)

/-- Common point-mass bound when trials are at most `M` and the penalty at most `A`. -/
def binomialLower (M : ℕ) (A : ℝ) : ℝ :=
  Real.exp (-A)/(2*Real.sqrt ((M : ℝ)+1))

/-- Product of the independent coordinate-binomial point probabilities. -/
def coinKernel {ι : Type*} [Fintype ι] (n r : ι → ℕ) : ℝ :=
  ∏ j, fairBinomial (n j) (r j)

/-- The genuine finite outcome space of independent binomial coordinates. -/
abbrev BinomialOutcome {ι : Type*} (n : ι → ℕ) := ∀ j, Fin (n j + 1)

def binomialOutcomeWeight {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (z : BinomialOutcome n) : ℝ := ∏ j, fairBinomial (n j) (z j).val

def shiftedBinomialPoint {ι : Type*} (n : ι → ℕ) (b : ι → ℤ)
    (z : BinomialOutcome n) : ι → ℤ := fun j => b j + ((z j).val : ℤ)

/-- Literal pushforward mass of independent binomial counts plus an integer baseline. -/
def shiftedBinomialMass {ι : Type*} [Fintype ι] (n : ι → ℕ) (b y : ι → ℤ) : ℝ := by
  classical
  exact ∑ z : BinomialOutcome n,
    if shiftedBinomialPoint n b z = y then binomialOutcomeWeight n z else 0

def shiftedBinomialSupport {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (b : ι → ℤ) : Finset (ι → ℤ) := by
  classical
  exact Finset.univ.image (shiftedBinomialPoint n b)

def shiftedBinomialMixtureSupport {Ω ι : Type*} [Fintype ι]
    (s : Finset Ω) (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) : Finset (ι → ℤ) := by
  classical
  exact s.biUnion (fun x => shiftedBinomialSupport (n x) (b x))

/-- Event mass for a summable, possibly unbounded revealed-history law. -/
def countableMass {Ω : Type*} (p : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑' x, if A x then p x else 0

def countableShiftedMass {Ω ι : Type*} [Fintype ι] (p : Ω → ℝ)
    (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) (y : ι → ℤ) : ℝ :=
  ∑' x, p x * shiftedBinomialMass (n x) (b x) y

/-- Common mass on a finite set. The full countable overlap is its supremum. -/
def overlapOn {Ω : Type*} (s : Finset Ω) (p q : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, min (p x) (q x)

/-- Error-sum contribution of a randomized binary test, with output-2 probability t. -/
def testErrorOn {Ω : Type*} (s : Finset Ω) (p q t : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, (p x * t x + q x * (1 - t x))

/-- Pointwise mass extracted at each member of a finite list of atom slots. -/
def extracted {Ω J : Type*} [DecidableEq Ω] [Fintype J]
    (atom : J → Ω) (α : ℝ) (x : Ω) : ℝ :=
  ∑ j, if atom j = x then α else 0

end

/- Source module: Probability. -/
noncomputable section
open scoped BigOperators

variable {Ω : Type*} [DecidableEq Ω]

theorem mass_nonneg (s : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) : 0 ≤ mass s p := by
  exact Finset.sum_nonneg hp

theorem mass_mono {s t : Finset Ω} {p : Ω → ℝ}
    (hst : s ⊆ t) (hp : ∀ x ∈ t, 0 ≤ p x) : mass s p ≤ mass t p := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun x hx _ => hp x hx)

/-- Finite Markov bound, without dividing by a possibly zero threshold. -/
theorem tail_mass_mul_le (s bad : Finset Ω) (p g : Ω → ℝ) (a : ℝ)
    (hbad : bad ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hlarge : ∀ x ∈ bad, a ≤ g x) :
    a * mass bad p ≤ ∑ x ∈ s, p x * g x := by
  calc
    a * mass bad p = ∑ x ∈ bad, p x * a := by
      simp only [mass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ ∑ x ∈ bad, p x * g x := by
      exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
        (hlarge x hx) (hp x (hbad hx)))
    _ ≤ ∑ x ∈ s, p x * g x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hbad
        (fun x hx _ => mul_nonneg (hp x hx) (hg x hx))

/-- The divided form used for the two Chebyshev estimates. -/
theorem tail_mass_le (s bad : Finset Ω) (p g : Ω → ℝ) (a M : ℝ)
    (ha : 0 < a) (hbad : bad ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hlarge : ∀ x ∈ bad, a ≤ g x)
    (hM : (∑ x ∈ s, p x * g x) ≤ M) : mass bad p ≤ M / a := by
  apply (le_div_iff₀ ha).2
  calc
    mass bad p * a = a * mass bad p := mul_comm _ _
    _ ≤ ∑ x ∈ s, p x * g x := tail_mass_mul_le s bad p g a hbad hp hg hlarge
    _ ≤ M := hM

/-- Two events of mass at least 3/4 intersect in mass at least 1/2. -/
theorem good_intersection (s u v : Finset Ω) (p : Ω → ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p) : (1 : ℝ)/2 ≤ mass (u ∩ v) p := by
  have hUnion : mass (u ∪ v) p ≤ 1 := by
    rw [← hs]
    exact mass_mono (Finset.union_subset hu hv) hp
  have hId : mass (u ∪ v) p + mass (u ∩ v) p = mass u p + mass v p := by
    exact Finset.sum_union_inter
  linarith

/-- Conditional averaging turns a good-event pointwise lower bound into actual mass. -/
theorem mixture_lower (s good : Finset Ω) (p k : Ω → ℝ) (c : ℝ)
    (hgood : good ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hk : ∀ x ∈ s, 0 ≤ k x) (hlocal : ∀ x ∈ good, c ≤ k x) :
    mass good p * c ≤ mixtureMass s p k := by
  calc
    mass good p * c = ∑ x ∈ good, p x * c := by
      simp only [mass, Finset.sum_mul]
    _ ≤ ∑ x ∈ good, p x * k x := by
      exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
        (hlocal x hx) (hp x (hgood hx)))
    _ ≤ mixtureMass s p k := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hgood
        (fun x hx _ => mul_nonneg (hp x hx) (hk x hx))

/-- Square Jensen for an explicitly normalized finite conditional law. -/
theorem finite_square_jensen {Ξ : Type*} (t : Finset Ξ) (q x : Ξ → ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    (∑ z ∈ t, q z * x z)^2 ≤ ∑ z ∈ t, q z * (x z)^2 := by
  let m : ℝ := ∑ z ∈ t, q z * x z
  have hnonneg : 0 ≤ ∑ z ∈ t, q z * (x z - m)^2 := by
    exact Finset.sum_nonneg (fun z hz => mul_nonneg (hq z hz) (sq_nonneg _))
  have hId : (∑ z ∈ t, q z * (x z - m)^2) =
      (∑ z ∈ t, q z * (x z)^2) - m^2 := by
    calc
      _ = ∑ z ∈ t, (q z * (x z)^2 - (2*m) * (q z * x z) + m^2 * q z) := by
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = (∑ z ∈ t, q z * (x z)^2) -
          (2*m) * (∑ z ∈ t, q z * x z) + m^2 * (∑ z ∈ t, q z) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [h1]; change _ - (2*m)*m + m^2*1 = _; ring
  rw [hId] at hnonneg
  change m^2 ≤ _
  linarith

/-- Conditional expectation contracts the centered second moment. -/
theorem centered_jensen {Ξ : Type*} (t : Finset Ξ) (q x : Ξ → ℝ) (u : ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    ((∑ z ∈ t, q z * x z) - u)^2 ≤ ∑ z ∈ t, q z * (x z-u)^2 := by
  have h := finite_square_jensen t q (fun z => x z-u) hq h1
  have hcenter : (∑ z ∈ t, q z * (x z-u)) = (∑ z ∈ t, q z*x z)-u := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1]
    ring
  rwa [hcenter] at h

/-- Coordinate-wise Jensen also contracts the full sum of centered squares. -/
theorem vector_centered_jensen {Ξ ι : Type*} [Fintype ι]
    (t : Finset Ξ) (q : Ξ → ℝ) (x : Ξ → ι → ℝ) (u : ι → ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    (∑ j, ((∑ z ∈ t, q z*x z j)-u j)^2) ≤
      ∑ z ∈ t, q z * ∑ j, (x z j-u j)^2 := by
  calc
    _ ≤ ∑ j, ∑ z ∈ t, q z * (x z j-u j)^2 := by
      exact Finset.sum_le_sum (fun j _ => centered_jensen t q (fun z => x z j) (u j) hq h1)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

/-- Extraction remains nonnegative even when atom slots coincide. -/
theorem extracted_le {J : Type*} [Fintype J] (atom : J → Ω)
    (p : Ω → ℝ) (α η : ℝ) (hα : 0 ≤ α)
    (hp : ∀ x, 0 ≤ p x) (hatom : ∀ j, η ≤ p (atom j))
    (hbudget : (Fintype.card J : ℝ)*α ≤ η) (x : Ω) :
    extracted atom α x ≤ p x := by
  classical
  by_cases hhit : ∃ j, atom j=x
  · obtain ⟨j,hj⟩ := hhit
    calc
      extracted atom α x ≤ ∑ _j : J, α := by
        exact Finset.sum_le_sum (fun j _ => by by_cases h : atom j=x <;> simp [extracted, h, hα])
      _ = (Fintype.card J : ℝ)*α := by simp
      _ ≤ η := hbudget
      _ ≤ p x := by simpa [hj] using hatom j
  · have hnone : ∀ j, atom j ≠ x := by simpa using hhit
    simpa [extracted, hnone] using hp x

theorem extracted_nonneg {J : Type*} [Fintype J] (atom : J → Ω)
    (α : ℝ) (hα : 0 ≤ α) (x : Ω) : 0 ≤ extracted atom α x := by
  classical
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> linarith

/-- A lower mass guarantee remains valid after residual subtraction. -/
theorem residual_nonneg {J : Type*} [Fintype J] (atom : J → Ω)
    (p : Ω → ℝ) (α η : ℝ) (hα : 0 ≤ α) (hp : ∀ x, 0 ≤ p x)
    (hatom : ∀ j, η ≤ p (atom j)) (hbudget : (Fintype.card J : ℝ)*α ≤ η)
    (x : Ω) : 0 ≤ p x - extracted atom α x := by
  exact sub_nonneg.mpr (extracted_le atom p α η hα hp hatom hbudget x)

end

/- Source module: Binomial. -/
noncomputable section
open scoped BigOperators

theorem fairBinomial_nonneg (n k : ℕ) : 0 ≤ fairBinomial n k := by
  unfold fairBinomial
  positivity

theorem fairBinomial_normalized (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), fairBinomial n k) = 1 := by
  unfold fairBinomial
  rw [← Finset.sum_div]
  have h : (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)) = (2 : ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h]
  exact div_self (by positivity)

theorem fairBinomial_mode (n k : ℕ) : fairBinomial n k ≤ fairBinomial n (n/2) := by
  unfold fairBinomial
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle k n) (by positivity)

/-- Exact successive ratio identity, including its zero boundary cases. -/
theorem fairBinomial_ratio (n k : ℕ) :
    fairBinomial n (k+1) * ((k+1 : ℕ) : ℝ) =
      fairBinomial n k * ((n-k : ℕ) : ℝ) := by
  unfold fairBinomial
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  exact_mod_cast Nat.choose_succ_right_eq n k

/-- A mass in any finite window lower-bounds the mode by its window size. -/
theorem window_mass_le_mode (n : ℕ) (t : Finset ℕ) :
    (∑ k ∈ t, fairBinomial n k) ≤ (t.card : ℝ)*fairBinomial n (n/2) := by
  calc
    _ ≤ ∑ _k ∈ t, fairBinomial n (n/2) := by
      exact Finset.sum_le_sum (fun k _ => fairBinomial_mode n k)
    _ = _ := by simp

/-- The elementary logarithmic estimate used for the central-binomial ratio. -/
theorem log_one_sub_lower {x : ℝ} (h0 : 0 ≤ x) (hhalf : x ≤ 1/2) :
    -2*x ≤ Real.log (1-x) := by
  have hpos : 0 < 1-x := by linarith
  have hId : (1-(1-x)⁻¹)*(1-x) = -x := by
    field_simp [ne_of_gt hpos]
    ring
  have hbound : -2*x ≤ 1-(1-x)⁻¹ := by
    apply (mul_le_mul_right hpos).mp
    rw [hId]
    have : 0 ≤ x*(1-2*x) := mul_nonneg h0 (by linarith)
    nlinarith
  exact hbound.trans (Real.one_sub_inv_le_log_of_pos hpos)

/-- Finite product version; no limiting approximation is used. -/
theorem product_one_sub_lower {ι : Type*} (t : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ t, 0 ≤ x i) (hxhalf : ∀ i ∈ t, x i ≤ 1/2) :
    Real.exp (-2 * ∑ i ∈ t, x i) ≤ ∏ i ∈ t, (1-x i) := by
  calc
    _ = ∏ i ∈ t, Real.exp (-2*x i) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ i ∈ t, (1-x i) := by
      apply Finset.prod_le_prod₀
      · intro i hi; exact (Real.exp_pos _).le
      · intro i hi
        have h := Real.exp_le_exp.mpr (log_one_sub_lower (hx0 i hi) (hxhalf i hi))
        rwa [Real.exp_log (by linarith [hxhalf i hi])] at h

/-- Product lower bound for actual independent fair-binomial coordinates. -/
theorem coinKernel_lower {ι : Type*} [Fintype ι] (n r : ι → ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hlocal : ∀ j, c ≤ fairBinomial (n j) (r j)) :
    c^(Fintype.card ι) ≤ coinKernel n r := by
  unfold coinKernel
  calc
    _ = ∏ _j : ι, c := by simp
    _ ≤ _ := by
      exact Finset.prod_le_prod₀ (fun _ _ => hc) (fun j _ => hlocal j)

end

/- Source module: CentralBinomial. -/
noncomputable section
open scoped BigOperators

theorem fairBinomial_even_recurrence (m : ℕ) :
    (2 * (m : ℝ) + 2) * fairBinomial (2 * (m + 1)) (m + 1) =
      (2 * (m : ℝ) + 1) * fairBinomial (2 * m) m := by
  have hn : (m + 1) * (2 * (m + 1)).choose (m + 1) =
      2 * (2 * m + 1) * (2 * m).choose m := by
    simpa only [Nat.centralBinom] using Nat.succ_mul_centralBinom_succ m
  have hr : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast hn
  have hp : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    ring
  unfold fairBinomial
  rw [hp]
  calc
    (2 * (m : ℝ) + 2) * (((2 * (m + 1)).choose (m + 1) : ℝ) /
        (4 * (2 : ℝ) ^ (2 * m))) =
        (((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ)) /
          (2 * (2 : ℝ) ^ (2 * m)) := by
      field_simp <;> ring
    _ = (2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) /
        (2 * (2 : ℝ) ^ (2 * m)) := by rw [hr]
    _ = (2 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      field_simp <;> ring

/-- Polynomial invariant for the central recurrence. -/
theorem central_square_step (m p q : ℝ) (hm : 0 ≤ m)
    (hrec : (2*m+2)*q = (2*m+1)*p)
    (hbound : 1 ≤ (4*m+1)*p^2) : 1 ≤ (4*m+5)*q^2 := by
  have hd : 0 < (2*m+2)^2 := sq_pos_of_pos (by linarith)
  have hid : (2*m+2)^2 * ((4*m+5)*q^2) =
      ((2*m+2)^2*(4*m+1)+1)*p^2 := by
    calc
      _ = (4*m+5)*((2*m+2)*q)^2 := by ring
      _ = (4*m+5)*((2*m+1)*p)^2 := by rw [hrec]
      _ = _ := by ring
  apply (mul_le_mul_left hd).mp
  calc
    (2*m+2)^2 * 1 ≤ (2*m+2)^2 * ((4*m+1)*p^2) :=
      mul_le_mul_of_nonneg_left hbound hd.le
    _ ≤ ((2*m+2)^2*(4*m+1)+1)*p^2 := by nlinarith [sq_nonneg p]
    _ = (2*m+2)^2 * ((4*m+5)*q^2) := hid.symm

theorem fairBinomial_even_square (m : ℕ) :
    1 ≤ (4 * (m : ℝ) + 1) * (fairBinomial (2*m) m)^2 := by
  induction m with
  | zero => norm_num [fairBinomial]
  | succ m ih =>
      have h := central_square_step (m : ℝ)
        (fairBinomial (2*m) m) (fairBinomial (2*(m+1)) (m+1))
        (Nat.cast_nonneg m) (fairBinomial_even_recurrence m) ih
      convert h using 1 <;> push_cast <;> ring

theorem fairBinomial_odd_even (m : ℕ) :
    fairBinomial (2*m+1) m = fairBinomial (2*(m+1)) (m+1) := by
  have hsym : (2*m+1).choose (m+1) = (2*m+1).choose m := by
    have h := Nat.choose_symm (show m+1 ≤ 2*m+1 by omega)
    simpa only [show 2*m+1-(m+1) = m by omega] using h.symm
  have hc : (2*(m+1)).choose (m+1) = 2 * (2*m+1).choose m := by
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Nat.choose_succ_succ, hsym]
    omega
  unfold fairBinomial
  rw [hc, show 2*(m+1) = (2*m+1)+1 by omega, pow_succ]
  push_cast
  field_simp <;> ring

/-- A uniform square lower bound at the actual mode, including both parities. -/
theorem fairBinomial_mode_square (n : ℕ) :
    1 ≤ 4 * ((n : ℝ)+1) * (fairBinomial n (n/2))^2 := by
  have hparity : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases hparity with hn | hn
  · have h := fairBinomial_even_square (n/2)
    rw [← hn] at h
    have hn' : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) := by exact_mod_cast hn
    have hm : 0 ≤ ((n/2 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · have h := fairBinomial_even_square (n/2+1)
    rw [← fairBinomial_odd_even, ← hn] at h
    have hn' : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) + 1 := by exact_mod_cast hn
    push_cast at h
    have hm : 0 ≤ ((n/2 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem fairBinomial_mode_lower (n : ℕ) :
    1 / (2 * Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n (n/2) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hs : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.2 hn
  have hsq := Real.sq_sqrt hn.le
  have hp := fairBinomial_nonneg n (n/2)
  have hb := fairBinomial_mode_square n
  have hmul : 1 ≤ 2 * Real.sqrt ((n : ℝ)+1) * fairBinomial n (n/2) := by
    have hnon : 0 ≤ 2 * Real.sqrt ((n : ℝ)+1) * fairBinomial n (n/2) := by positivity
    have heq : (2 * Real.sqrt ((n : ℝ)+1) * fairBinomial n (n/2))^2 =
        4 * ((n : ℝ)+1) * (fairBinomial n (n/2))^2 := by
      calc
        _ = 4 * (Real.sqrt ((n : ℝ)+1))^2 * (fairBinomial n (n/2))^2 := by ring
        _ = _ := by rw [hsq]
    apply (sq_le_sq₀ (by norm_num) hnon).mp
    simpa only [one_pow, heq] using hb
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt ((n : ℝ)+1))).2
  nlinarith

theorem central_ratio_factor (N M J : ℝ) (hN : 0 < N) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hlo : 2*M ≤ N) (hhi : N ≤ 2*M+2) :
    (1-4*(J+1)/N)*(M+J+1) ≤ N-M-J := by
  have hpoly : N*(2*M+2*J+1-N) ≤ 4*(J+1)*(M+J+1) := by
    calc
      _ ≤ N*(2*J+2) := mul_le_mul_of_nonneg_left (by linarith) hN.le
      _ ≤ (2*M+2)*(2*J+2) := mul_le_mul_of_nonneg_right hhi (by linarith)
      _ ≤ _ := by nlinarith [sq_nonneg J]
  have hdiv : (4*(J+1)/N)*N = 4*(J+1) := div_mul_cancel₀ _ hN.ne'
  have hid := congrArg (fun x : ℝ => x*(M+J+1)) hdiv
  apply (mul_le_mul_right hN).mp
  nlinarith

/-- One exact upward step from the mode, with a numerical relative lower bound. -/
theorem fairBinomial_upper_step (n j : ℕ) (hn : 0 < n) (hj : 8*(j+1) ≤ n) :
    (1-4*((j : ℝ)+1)/(n : ℝ))*fairBinomial n (n/2+j) ≤
      fairBinomial n (n/2+(j+1)) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : n/2+j ≤ n := by omega
  have hden : 0 < ((n/2+j+1 : ℕ) : ℝ) := by positivity
  have hcoeff : (1-4*((j : ℝ)+1)/(n : ℝ))*((n/2+j+1 : ℕ) : ℝ) ≤
      ((n-(n/2+j) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    exact central_ratio_factor (n : ℝ) ((n/2 : ℕ) : ℝ) (j : ℝ)
      hnr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast (show 2*(n/2) ≤ n by omega))
      (by exact_mod_cast (show n ≤ 2*(n/2)+2 by omega))
  have hrec := fairBinomial_ratio n (n/2+j)
  apply (mul_le_mul_right hden).mp
  calc
    ((1-4*((j : ℝ)+1)/(n : ℝ))*fairBinomial n (n/2+j)) *
        ((n/2+j+1 : ℕ) : ℝ) =
        ((1-4*((j : ℝ)+1)/(n : ℝ))*((n/2+j+1 : ℕ) : ℝ)) *
          fairBinomial n (n/2+j) := by ring
    _ ≤ ((n-(n/2+j) : ℕ) : ℝ)*fairBinomial n (n/2+j) :=
      mul_le_mul_of_nonneg_right hcoeff (fairBinomial_nonneg _ _)
    _ = fairBinomial n (n/2+(j+1))*((n/2+j+1 : ℕ) : ℝ) := by
      simpa only [Nat.add_assoc, mul_comm] using hrec.symm

theorem fairBinomial_upper_product (n s : ℕ) (hn : 0 < n) (hs : 8*s ≤ n) :
    fairBinomial n (n/2) *
      (∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ))) ≤
        fairBinomial n (n/2+s) := by
  revert hs
  induction s with
  | zero => intro hs; simp
  | succ s ih =>
      intro hs
      have hprev : 8*s ≤ n := by omega
      have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
      have hsreal : 8*((s : ℝ)+1) ≤ (n : ℝ) := by exact_mod_cast hs
      have hhalf : 4*((s : ℝ)+1)/(n : ℝ) ≤ 1/2 :=
        (div_le_iff₀ hnr).mpr (by linarith)
      have hfac : 0 ≤ 1-4*((s : ℝ)+1)/(n : ℝ) := by linarith
      rw [Finset.prod_range_succ]
      calc
        _ = (1-4*((s : ℝ)+1)/(n : ℝ)) *
            (fairBinomial n (n/2) *
              ∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ))) := by ring
        _ ≤ (1-4*((s : ℝ)+1)/(n : ℝ))*fairBinomial n (n/2+s) :=
          mul_le_mul_of_nonneg_left (ih hprev) hfac
        _ ≤ fairBinomial n (n/2+(s+1)) := fairBinomial_upper_step n s hn hs

theorem sum_range_cast_add_one (s : ℕ) :
    (∑ j ∈ Finset.range s, ((j : ℝ)+1)) = (s : ℝ)*((s : ℝ)+1)/2 := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

theorem central_ratio_product_lower (n s : ℕ) (hn : 0 < n) (hs : 8*s ≤ n) :
    Real.exp (-4*(s : ℝ)*((s : ℝ)+1)/(n : ℝ)) ≤
      ∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ)) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx0 : ∀ j ∈ Finset.range s, 0 ≤ 4*((j : ℝ)+1)/(n : ℝ) := by
    intro j hj
    positivity
  have hxhalf : ∀ j ∈ Finset.range s, 4*((j : ℝ)+1)/(n : ℝ) ≤ 1/2 := by
    intro j hj
    have hjn : 8*(j+1) ≤ n := by have := Finset.mem_range.mp hj; omega
    have hjr : 8*((j : ℝ)+1) ≤ (n : ℝ) := by exact_mod_cast hjn
    exact (div_le_iff₀ hnr).mpr (by linarith)
  have hsum : (∑ j ∈ Finset.range s, 4*((j : ℝ)+1)/(n : ℝ)) =
      2*(s : ℝ)*((s : ℝ)+1)/(n : ℝ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_range_cast_add_one]
    ring
  have h := product_one_sub_lower (Finset.range s)
    (fun j => 4*((j : ℝ)+1)/(n : ℝ)) hx0 hxhalf
  rw [hsum] at h
  convert h using 1 <;> congr 1 <;> ring

/-- Complete all-size local bound on the upper side of the mode. -/
theorem fairBinomial_upper_lower (n s : ℕ) (hn : 0 < n) (hs : 8*s ≤ n) :
    Real.exp (-4*(s : ℝ)*((s : ℝ)+1)/(n : ℝ)) /
      (2*Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n (n/2+s) := by
  calc
    _ = (1/(2*Real.sqrt ((n : ℝ)+1))) *
        Real.exp (-4*(s : ℝ)*((s : ℝ)+1)/(n : ℝ)) := by ring
    _ ≤ fairBinomial n (n/2) *
        (∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ))) :=
      mul_le_mul (fairBinomial_mode_lower n) (central_ratio_product_lower n s hn hs)
        (Real.exp_pos _).le (fairBinomial_nonneg _ _)
    _ ≤ _ := fairBinomial_upper_product n s hn hs

theorem fairBinomial_reflect (n r : ℕ) (hr : r ≤ n) :
    fairBinomial n (n-r) = fairBinomial n r := by
  unfold fairBinomial
  rw [Nat.choose_symm hr]

/-- Complete all-size bound at every central integer, using a computed radius.
The hypotheses are only trial/radius arithmetic; no probability bound is assumed. -/
theorem fairBinomial_local_lower (n r : ℕ) (hn : 0 < n) (hr : r ≤ n)
    (hrad : 8*(max r (n-r)-n/2) ≤ n) :
    Real.exp (-4*((max r (n-r)-n/2 : ℕ) : ℝ)*
        (((max r (n-r)-n/2 : ℕ) : ℝ)+1)/(n : ℝ)) /
      (2*Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n r := by
  have hmiddle : n/2 ≤ max r (n-r) := by omega
  have hindex : n/2+(max r (n-r)-n/2) = max r (n-r) := by omega
  have hp : fairBinomial n (max r (n-r)) = fairBinomial n r := by
    rcases le_total r (n-r) with h | h
    · rw [max_eq_right h, fairBinomial_reflect n r hr]
    · rw [max_eq_left h]
  have h := fairBinomial_upper_lower n (max r (n-r)-n/2) hn hrad
  rwa [hindex, hp] at h

theorem binomialLower_pos (M : ℕ) (A : ℝ) : 0 < binomialLower M A := by
  unfold binomialLower
  positivity

/-- A common central bound obtained entirely from trial and radius arithmetic. -/
theorem fairBinomial_uniform_lower (n r M : ℕ) (A : ℝ)
    (hn : 0 < n) (hr : r ≤ n) (hrad : 8*binomialRadius n r ≤ n)
    (hM : n ≤ M) (hA : binomialPenalty n r ≤ A) :
    binomialLower M A ≤ fairBinomial n r := by
  have hexp : Real.exp (-A) ≤ Real.exp (-binomialPenalty n r) :=
    Real.exp_le_exp.mpr (by linarith)
  have hden : 2*Real.sqrt ((n : ℝ)+1) ≤ 2*Real.sqrt ((M : ℝ)+1) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.add_le_add_right hM 1
  have hlocal : Real.exp (-binomialPenalty n r)/(2*Real.sqrt ((n : ℝ)+1)) ≤
      fairBinomial n r := by
    simpa only [binomialPenalty, binomialRadius, neg_div, neg_mul] using
      fairBinomial_local_lower n r hn hr hrad
  exact (div_le_div₀ (Real.exp_pos _).le hexp (by positivity) hden).trans hlocal

theorem binomialRadius_le (n r : ℕ) (hr : r ≤ n) :
    (binomialRadius n r : ℝ) ≤ |(r : ℝ)-(n : ℝ)/2|+1 := by
  have hmid : n/2 ≤ max r (n-r) := by omega
  have hf : (n : ℝ) ≤ 2*((n/2 : ℕ) : ℝ)+1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hm : ((max r (n-r) : ℕ) : ℝ) ≤ (n : ℝ)/2 + |(r : ℝ)-(n : ℝ)/2| := by
    rcases le_total r (n-r) with h | h
    · rw [max_eq_right h, Nat.cast_sub hr]
      linarith [neg_abs_le ((r : ℝ)-(n : ℝ)/2)]
    · rw [max_eq_left h]
      linarith [le_abs_self ((r : ℝ)-(n : ℝ)/2)]
  unfold binomialRadius
  rw [Nat.cast_sub hmid]
  linarith

/-- The complete square-root-window bound, with explicit universal constants. -/
theorem fairBinomial_sqrt_lower (n r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsize : 64*(C+1)^2 ≤ (n : ℝ))
    (hcenter : |(r : ℝ)-(n : ℝ)/2| ≤ C*Real.sqrt (n : ℝ)) :
    Real.exp (-16*(C+1)^2)/(2*Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n r := by
  have hnr : 0 < (n : ℝ) := by nlinarith [sq_nonneg C]
  have hn : 0 < n := by exact_mod_cast hnr
  have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (n : ℝ))^2 = (n : ℝ) := Real.sq_sqrt hnr.le
  have hsmall : 8*(C+1) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by linarith
  have hwindow : 8*(C*Real.sqrt (n : ℝ)+1) ≤ (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hsmall hs0
    nlinarith
  have hrReal : (r : ℝ) ≤ (n : ℝ) := by
    have hu := (abs_le.mp hcenter).2
    linarith
  have hr : r ≤ n := by exact_mod_cast hrReal
  have hd : (binomialRadius n r : ℝ) ≤ C*Real.sqrt (n : ℝ)+1 :=
    (binomialRadius_le n r hr).trans (by linarith)
  have hrad : 8*binomialRadius n r ≤ n := by
    have h : 8*(binomialRadius n r : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h
  have hd0 : 0 ≤ (binomialRadius n r : ℝ) := Nat.cast_nonneg _
  have hdu : (binomialRadius n r : ℝ) ≤ (C+1)*Real.sqrt (n : ℝ) := by nlinarith
  have hdv : (binomialRadius n r : ℝ)+1 ≤ (C+2)*Real.sqrt (n : ℝ) := by nlinarith
  have hprod := mul_le_mul hdu hdv (by linarith : 0 ≤ (binomialRadius n r : ℝ)+1)
    (mul_nonneg (by linarith : 0 ≤ C+1) hs0)
  have hcoef : 4*(C+1)*(C+2) ≤ 16*(C+1)^2 := by nlinarith [sq_nonneg C]
  have hpen : binomialPenalty n r ≤ 16*(C+1)^2 := by
    unfold binomialPenalty
    apply (div_le_iff₀ hnr).mpr
    calc
      4*(binomialRadius n r : ℝ)*((binomialRadius n r : ℝ)+1) ≤
          4*((C+1)*Real.sqrt (n : ℝ)*((C+2)*Real.sqrt (n : ℝ))) := by nlinarith
      _ = 4*(C+1)*(C+2)*(n : ℝ) := by
        calc
          _ = 4*(C+1)*(C+2)*(Real.sqrt (n : ℝ))^2 := by ring
          _ = _ := by rw [hs2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hnr.le
  exact fairBinomial_uniform_lower n r n (16*(C+1)^2) hn hr hrad le_rfl hpen

/-- The manuscript's central-binomial estimate, now proved for every admissible size. -/
theorem fairBinomial_paper_lower (n r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsize : 64*(C+1)^2 ≤ (n : ℝ))
    (hcenter : |(r : ℝ)-(n : ℝ)/2| ≤ C*Real.sqrt (n : ℝ)) :
    Real.exp (-16*(C+1)^2)/(6*Real.sqrt (n : ℝ)) ≤ fairBinomial n r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith [sq_nonneg C]
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have hs2 := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hs : Real.sqrt ((n : ℝ)+1) ≤ 3*Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hden : 2*Real.sqrt ((n : ℝ)+1) ≤ 6*Real.sqrt (n : ℝ) := by linarith
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden).trans
    (fairBinomial_sqrt_lower n r C hC hsize hcenter)

end

/- Source module: ShiftedBinomial. -/
noncomputable section
open scoped BigOperators Classical

theorem binomialOutcomeWeight_nonneg {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (z : BinomialOutcome n) : 0 ≤ binomialOutcomeWeight n z := by
  exact Finset.prod_nonneg (fun j _ => fairBinomial_nonneg _ _)

theorem binomialOutcomeWeight_normalized {ι : Type*} [Fintype ι]
    (n : ι → ℕ) : (∑ z : BinomialOutcome n, binomialOutcomeWeight n z) = 1 := by
  classical
  unfold binomialOutcomeWeight
  rw [← Fintype.prod_sum]
  have hcoord : ∀ j, (∑ r : Fin (n j + 1), fairBinomial (n j) r.val) = 1 := by
    intro j
    rw [Fin.sum_univ_eq_sum_range]
    exact fairBinomial_normalized (n j)
  simp [hcoord]

theorem shiftedBinomialPoint_injective {ι : Type*} (n : ι → ℕ) (b : ι → ℤ) :
    Function.Injective (shiftedBinomialPoint n b) := by
  intro z w h
  funext j
  apply Fin.ext
  have hj := congrFun h j
  change b j + ((z j).val : ℤ) = b j + ((w j).val : ℤ) at hj
  have heq := add_left_cancel hj
  exact_mod_cast heq

theorem shiftedBinomialMass_nonneg {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) : 0 ≤ shiftedBinomialMass n b y := by
  classical
  unfold shiftedBinomialMass
  apply Finset.sum_nonneg
  intro z _
  split_ifs
  · exact binomialOutcomeWeight_nonneg n z
  · exact le_rfl

theorem shiftedBinomialMass_le_one {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) : shiftedBinomialMass n b y ≤ 1 := by
  classical
  unfold shiftedBinomialMass
  rw [← binomialOutcomeWeight_normalized n]
  apply Finset.sum_le_sum
  intro z _
  split_ifs
  · exact le_rfl
  · exact binomialOutcomeWeight_nonneg n z

/-- The pushforward point mass is derived from injectivity, not assumed. -/
theorem shiftedBinomialMass_at_outcome {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b : ι → ℤ) (z : BinomialOutcome n) :
    shiftedBinomialMass n b (shiftedBinomialPoint n b z) = binomialOutcomeWeight n z := by
  classical
  unfold shiftedBinomialMass
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    have hp : shiftedBinomialPoint n b w ≠ shiftedBinomialPoint n b z := by
      intro h
      exact hw (shiftedBinomialPoint_injective n b h)
    exact if_neg hp
  · simp

/-- The actual observation masses sum to one on their explicit finite support. -/
theorem shiftedBinomialMass_normalized {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b : ι → ℤ) :
    (∑ y ∈ shiftedBinomialSupport n b, shiftedBinomialMass n b y) = 1 := by
  classical
  unfold shiftedBinomialSupport
  rw [Finset.sum_image (shiftedBinomialPoint_injective n b).injOn]
  simp_rw [shiftedBinomialMass_at_outcome]
  exact binomialOutcomeWeight_normalized n

theorem finite_binomial_experiment_normalized {Ω ι : Type*} [Fintype ι]
    (s : Finset Ω) (p : Ω → ℝ) (n : Ω → ι → ℕ) (hp : mass s p = 1) :
    (∑ x ∈ s, ∑ z : BinomialOutcome (n x), p x * binomialOutcomeWeight (n x) z) = 1 := by
  simp_rw [← Finset.mul_sum, binomialOutcomeWeight_normalized, mul_one]
  exact hp

theorem shiftedBinomialMass_zero_outside {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) (hy : y ∉ shiftedBinomialSupport n b) :
    shiftedBinomialMass n b y = 0 := by
  classical
  have hnone : ∀ z : BinomialOutcome n, shiftedBinomialPoint n b z ≠ y := by
    intro z hz
    exact hy (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩)
  simp [shiftedBinomialMass, hnone]

theorem shiftedBinomialMass_normalized_on {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b : ι → ℤ) (t : Finset (ι → ℤ))
    (ht : shiftedBinomialSupport n b ⊆ t) :
    (∑ y ∈ t, shiftedBinomialMass n b y) = 1 := by
  classical
  calc
    _ = ∑ y ∈ shiftedBinomialSupport n b, shiftedBinomialMass n b y :=
      (Finset.sum_subset ht (fun y _ hy => shiftedBinomialMass_zero_outside n b y hy)).symm
    _ = 1 := shiftedBinomialMass_normalized n b

/-- The finite mixture's actual observation masses are normalized on their union support. -/
theorem shiftedBinomialMixture_normalized {Ω ι : Type*} [Fintype ι]
    (s : Finset Ω) (p : Ω → ℝ) (n : Ω → ι → ℕ) (b : Ω → ι → ℤ)
    (hp : mass s p = 1) :
    (∑ y ∈ shiftedBinomialMixtureSupport s n b,
      mixtureMass s p (fun x => shiftedBinomialMass (n x) (b x) y)) = 1 := by
  classical
  unfold mixtureMass
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ s, p x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum]
      have hsub : shiftedBinomialSupport (n x) (b x) ⊆ shiftedBinomialMixtureSupport s n b := by
        intro y hy
        exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
      rw [shiftedBinomialMass_normalized_on (n x) (b x) _ hsub, mul_one]
    _ = 1 := hp

/-- Complete local mass bound for an actual shifted integer observation. -/
theorem shiftedBinomialMass_lower {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) (M : ℕ) (A : ℝ)
    (hcenter : ∀ j, 0 < n j ∧ 0 ≤ y j-b j ∧ y j-b j ≤ (n j : ℤ) ∧
      8*binomialRadius (n j) (y j-b j).toNat ≤ n j ∧ n j ≤ M ∧
        binomialPenalty (n j) (y j-b j).toNat ≤ A) :
    (binomialLower M A)^(Fintype.card ι) ≤ shiftedBinomialMass n b y := by
  classical
  let z : BinomialOutcome n := fun j =>
    ⟨(y j-b j).toNat, by
      have h : (y j-b j).toNat ≤ n j := Int.toNat_le.mpr (hcenter j).2.2.1
      omega⟩
  have hz : shiftedBinomialPoint n b z = y := by
    funext j
    change b j + (((y j-b j).toNat : ℕ) : ℤ) = y j
    rw [Int.toNat_of_nonneg (hcenter j).2.1]
    omega
  rw [← hz, shiftedBinomialMass_at_outcome]
  change (binomialLower M A)^(Fintype.card ι) ≤
    coinKernel n (fun j => (z j).val)
  apply coinKernel_lower n (fun j => (z j).val) (binomialLower M A) (binomialLower_pos M A).le
  intro j
  obtain ⟨hn, hlo, hhi, hrad, hM, hA⟩ := hcenter j
  exact fairBinomial_uniform_lower (n j) (y j-b j).toNat M A hn
    (Int.toNat_le.mpr hhi) hrad hM hA

end

/- Source module: WordWalk. -/
def wordEnd {A S : Type*} (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: w => wordEnd step (step s a) w

def wordReward {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) : List A → G
  | [] => 0
  | a :: w => emit s a + wordReward step emit (step s a) w

def wordScan {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) (w : List A) : S × G :=
  (wordEnd step s w, wordReward step emit s w)

theorem wordEnd_append {A S : Type*} (step : S → A → S)
    (s : S) (u v : List A) :
    wordEnd step s (u ++ v) = wordEnd step (wordEnd step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, wordEnd, ih]

theorem wordReward_append {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) (u v : List A) :
    wordReward step emit s (u ++ v) =
      wordReward step emit s u + wordReward step emit (wordEnd step s u) v := by
  induction u generalizing s with
  | nil => simp [wordReward, wordEnd]
  | cons a u ih => simp only [List.cons_append, wordReward, wordEnd, ih, add_assoc]

theorem wordScan_append {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) (u v : List A) :
    wordScan step emit s (u ++ v) =
      (wordEnd step (wordEnd step s u) v,
       wordReward step emit s u + wordReward step emit (wordEnd step s u) v) := by
  simp only [wordScan, wordEnd_append, wordReward_append]

/-- A reset marker and two loops make a replacement independent of both
surrounding contexts.  In the application, `G = I → ℤ` and `delta` is one
coordinate basis vector. -/
theorem protected_loop_difference {A S G : Type*} [AddCommGroup G]
    (step : S → A → S) (emit : S → A → G)
    (s q : S) (marker u v pre post : List A) (delta : G)
    (hreset : ∀ r, wordEnd step r marker = s)
    (hu : wordEnd step s u = s) (hv : wordEnd step s v = s)
    (hdiff : wordReward step emit s v - wordReward step emit s u = delta) :
    wordReward step emit q (pre ++ marker ++ v ++ marker ++ post) -
      wordReward step emit q (pre ++ marker ++ u ++ marker ++ post) = delta := by
  simp only [wordReward_append, wordEnd_append, hreset, hu, hv]
  calc
    _ = wordReward step emit s v - wordReward step emit s u := by abel
    _ = delta := hdiff

theorem protected_loop_endpoint {A S : Type*}
    (step : S → A → S) (s q : S) (marker u v pre post : List A)
    (hreset : ∀ r, wordEnd step r marker = s) :
    wordEnd step q (pre ++ marker ++ v ++ marker ++ post) =
      wordEnd step q (pre ++ marker ++ u ++ marker ++ post) := by
  simp only [wordEnd_append, hreset]

/-- A block replacement with a state-independent reward increment. -/
structure WordReplacement (A G : Type*) where
  left : List A
  right : List A
  delta : G
  chosen : Bool

namespace WordReplacement

def selected {A G : Type*} (p : WordReplacement A G) : List A :=
  if p.chosen then p.right else p.left

def increment {A G : Type*} [Zero G] (p : WordReplacement A G) : G :=
  if p.chosen then p.delta else 0

end WordReplacement

/-- Simultaneous switches add their increments exactly, even when arbitrary
residual blocks are interspersed.  A residual block uses equal left/right
words and zero increment. -/
theorem many_word_replacements {A S G : Type*} [AddCommGroup G]
    (step : S → A → S) (emit : S → A → G)
    (pairs : List (WordReplacement A G)) (q : S)
    (hend : ∀ p ∈ pairs, ∀ r,
      wordEnd step r p.right = wordEnd step r p.left)
    (hrew : ∀ p ∈ pairs, ∀ r,
      wordReward step emit r p.right = wordReward step emit r p.left + p.delta) :
    wordEnd step q (pairs.map WordReplacement.selected).flatten =
        wordEnd step q (pairs.map WordReplacement.left).flatten ∧
    wordReward step emit q (pairs.map WordReplacement.selected).flatten =
      wordReward step emit q (pairs.map WordReplacement.left).flatten +
        (pairs.map WordReplacement.increment).sum := by
  induction pairs generalizing q with
  | nil => simp [wordEnd, wordReward]
  | cons p ps ih =>
      have hendp := hend p (by simp)
      have hrewp := hrew p (by simp)
      have hendps : ∀ x ∈ ps, ∀ r,
          wordEnd step r x.right = wordEnd step r x.left := by
        intro x hx r
        exact hend x (by simp [hx]) r
      have hrewps : ∀ x ∈ ps, ∀ r,
          wordReward step emit r x.right = wordReward step emit r x.left + x.delta := by
        intro x hx r
        exact hrew x (by simp [hx]) r
      have ht := ih (wordEnd step q p.left) hendps hrewps
      have hpEnd : wordEnd step q p.selected = wordEnd step q p.left := by
        cases hc : p.chosen <;> simp [WordReplacement.selected, hc, hendp]
      have hpReward : wordReward step emit q p.selected =
          wordReward step emit q p.left + p.increment := by
        cases hc : p.chosen <;>
          simp [WordReplacement.selected, WordReplacement.increment, hc, hrewp]
      simp only [List.map_cons, List.flatten_cons, List.sum_cons,
        wordEnd_append, wordReward_append, hpEnd]
      constructor
      · exact ht.1
      · rw [hpReward, ht.2]
        abel

/-- Indicator vector of one edge or state. -/
def basisCount {I : Type*} [DecidableEq I] (i : I) : I → ℤ :=
  fun j => if j = i then 1 else 0

/-- The edge counts of the literal run through a labelled directed graph. -/
def walkCounts {A S : Type*} [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (w : List A) : S × A → ℤ :=
  wordReward step (fun r a => basisCount (r, a)) s w

def flowBoundary {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] (step : S → A → S) (c : S × A → ℤ) (v : S) : ℤ :=
  ∑ e, c e * ((if v = e.1 then 1 else 0) - (if v = step e.1 e.2 then 1 else 0))

theorem flowBoundary_zero {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] (step : S → A → S) (v : S) :
    flowBoundary step (fun _ => 0) v = 0 := by
  simp [flowBoundary]

theorem flowBoundary_add {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] (step : S → A → S) (c d : S × A → ℤ) (v : S) :
    flowBoundary step (c + d) v = flowBoundary step c v + flowBoundary step d v := by
  simp [flowBoundary, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem flowBoundary_basis {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (a : A) (v : S) :
    flowBoundary step (basisCount (s, a)) v =
      (if v = s then 1 else 0) - (if v = step s a then 1 else 0) := by
  simp [flowBoundary, basisCount, ite_mul]

/-- The balance equation is obtained from actual word counts, by telescoping. -/
theorem walkCounts_boundary {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (w : List A) (v : S) :
    flowBoundary step (walkCounts step s w) v =
      (if v = s then 1 else 0) - (if v = wordEnd step s w then 1 else 0) := by
  induction w generalizing s with
  | nil => simp [walkCounts, wordReward, wordEnd, flowBoundary]
  | cons a w ih =>
      change flowBoundary step (basisCount (s, a) + walkCounts step (step s a) w) v = _
      rw [flowBoundary_add, flowBoundary_basis, ih]
      simp only [wordEnd]
      abel

theorem closed_walk_circulation {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (w : List A)
    (hclosed : wordEnd step s w = s) :
    ∀ v, flowBoundary step (walkCounts step s w) v = 0 := by
  intro v
  rw [walkCounts_boundary, hclosed]
  exact sub_self _

/-! The literal suffix reader for k-mers.  A state stores the preceding
`width = k - 1` letters in reverse order. -/

def suffixStepCore {A : Type*} (width : ℕ) (s : List A) (a : A) : List A :=
  (a :: s).take width

theorem take_append_truncated {A : Type*} (width : ℕ) (u v : List A) :
    (u ++ v.take width).take width = (u ++ v).take width := by
  simp [List.take_append, List.take_take,
    Nat.min_eq_left (Nat.sub_le width u.length),
    Nat.min_eq_right (Nat.sub_le width u.length)]

/-- This identifies the automaton state with the actual suffix of a word. -/
theorem suffix_reader_formula {A : Type*} (width : ℕ) (s w : List A) :
    wordEnd (suffixStepCore width) (s.take width) w =
      (w.reverse ++ s).take width := by
  induction w generalizing s with
  | nil => simp [wordEnd]
  | cons a w ih =>
      change wordEnd (suffixStepCore width) ((a :: s.take width).take width) w = _
      rw [ih]
      simpa [List.reverse_cons, List.append_assoc] using
        take_append_truncated width (w.reverse ++ [a]) s

def SuffixState (A : Type*) (width : ℕ) := {s : List A // s.length = width}

def suffixStep {A : Type*} (width : ℕ) (s : SuffixState A width) (a : A) :
    SuffixState A width :=
  ⟨suffixStepCore width s.val a, by simp [suffixStepCore, s.property]⟩

def constantSuffix {A : Type*} (width : ℕ) (a : A) : SuffixState A width :=
  ⟨List.replicate width a, by simp⟩

theorem suffix_end_value {A : Type*} (width : ℕ)
    (s : SuffixState A width) (w : List A) :
    (wordEnd (suffixStep width) s w).val = wordEnd (suffixStepCore width) s.val w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      change (wordEnd (suffixStep width) (suffixStep width s a) w).val =
        wordEnd (suffixStepCore width) (suffixStepCore width s.val a) w
      exact ih (suffixStep width s a)

/-- The actual constant marker erases every possible preceding suffix. -/
theorem constant_marker_resets {A : Type*} (width length : ℕ) (a : A)
    (hlen : width ≤ length) (s : SuffixState A width) :
    wordEnd (suffixStep width) s (List.replicate length a) = constantSuffix width a := by
  apply Subtype.ext
  rw [suffix_end_value]
  have hs : s.val.take width = s.val := List.take_of_length_le (le_of_eq s.property)
  have hr := suffix_reader_formula width s.val (List.replicate length a)
  rw [hs] at hr
  simpa [constantSuffix, List.reverse_replicate, List.take_append,
    Nat.min_eq_left hlen, Nat.sub_eq_zero_of_le hlen] using hr

/-- A suffix state followed by its next character is the literal k-word.
Using a coordinate feature as `feature` gives the projected spectrum reader. -/
def kmerEmission {A G : Type*} (width : ℕ) (feature : List A → G)
    (s : SuffixState A width) (a : A) : G := feature (s.val.reverse ++ [a])

theorem emitted_word_length {A : Type*} (width : ℕ)
    (s : SuffixState A width) (a : A) :
    (s.val.reverse ++ [a]).length = width + 1 := by
  simp [s.property]

/-- Concrete de Bruijn specialization of the protected-template identity. -/
theorem kmer_template_difference {A G : Type*} [AddCommGroup G]
    (width length : ℕ) (a : A) (hlen : width ≤ length)
    (feature : List A → G) (q : SuffixState A width)
    (u v pre post : List A) (delta : G)
    (hu : wordEnd (suffixStep width) (constantSuffix width a) u = constantSuffix width a)
    (hv : wordEnd (suffixStep width) (constantSuffix width a) v = constantSuffix width a)
    (hdiff : wordReward (suffixStep width) (kmerEmission width feature)
        (constantSuffix width a) v -
      wordReward (suffixStep width) (kmerEmission width feature)
        (constantSuffix width a) u = delta) :
    wordReward (suffixStep width) (kmerEmission width feature) q
        (pre ++ List.replicate length a ++ v ++ List.replicate length a ++ post) -
      wordReward (suffixStep width) (kmerEmission width feature) q
        (pre ++ List.replicate length a ++ u ++ List.replicate length a ++ post) = delta := by
  exact protected_loop_difference (suffixStep width) (kmerEmission width feature)
    (constantSuffix width a) q (List.replicate length a) u v pre post delta
    (constant_marker_resets width length a hlen) hu hv hdiff

/- Source module: Main. -/
noncomputable section
open scoped BigOperators
variable {Ω : Type*} [DecidableEq Ω]

/-- The finite conditional-binomial smoothing conclusion, from its two actual good events. -/
theorem finite_smoothing_from_local_bound {ι : Type*} [Fintype ι]
    (s u v : Finset Ω) (p : Ω → ℝ) (n r : Ω → ι → ℕ) (c : ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p) (hc : 0 ≤ c)
    (hlocal : ∀ x ∈ u ∩ v, ∀ j, c ≤ fairBinomial (n x j) (r x j)) :
    (1 : ℝ)/2*c^(Fintype.card ι) ≤
      mixtureMass s p (fun x => coinKernel (n x) (r x)) := by
  have hgood := good_intersection s u v p hu hv hp hs hU hV
  have hker : ∀ x ∈ s, 0 ≤ coinKernel (n x) (r x) := by
    intro x hx
    exact Finset.prod_nonneg (fun j _ => fairBinomial_nonneg _ _)
  have hbound := mixture_lower s (u ∩ v) p (fun x => coinKernel (n x) (r x))
      (c^(Fintype.card ι)) (fun x hx => hu (Finset.mem_inter.mp hx).1) hp hker
      (fun x hx => coinKernel_lower (n x) (r x) c hc (hlocal x hx))
  exact (mul_le_mul_of_nonneg_right hgood (pow_nonneg hc _)).trans hbound

/-- Finite conditional-binomial smoothing with the probability lower bound proved.
Only explicit arithmetic location conditions on the actual trial counts and
requested coordinates are supplied. -/
theorem finite_smoothing_coordinates {ι : Type*} [Fintype ι]
    (s u v : Finset Ω) (p : Ω → ℝ) (n r : Ω → ι → ℕ) (M : ℕ) (A : ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p)
    (hcenter : ∀ x ∈ u ∩ v, ∀ j,
      0 < n x j ∧ r x j ≤ n x j ∧ 8*binomialRadius (n x j) (r x j) ≤ n x j ∧
        n x j ≤ M ∧ binomialPenalty (n x j) (r x j) ≤ A) :
    (1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι) ≤
      mixtureMass s p (fun x => coinKernel (n x) (r x)) := by
  apply finite_smoothing_from_local_bound s u v p n r (binomialLower M A)
    hu hv hp hs hU hV (binomialLower_pos M A).le
  intro x hx j
  obtain ⟨hn, hr, hrad, hM, hA⟩ := hcenter x hx j
  exact fairBinomial_uniform_lower (n x j) (r x j) M A hn hr hrad hM hA

/-- Smoothing for the normalized finite experiment that actually observes baseline
plus independent binomial counts. No point-mass lower bound is hypothesized. -/
theorem finite_smoothing {ι : Type*} [Fintype ι]
    (s u v : Finset Ω) (p : Ω → ℝ) (n : Ω → ι → ℕ) (b : Ω → ι → ℤ)
    (y : ι → ℤ) (M : ℕ) (A : ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p)
    (hcenter : ∀ x ∈ u ∩ v, ∀ j,
      0 < n x j ∧ 0 ≤ y j-b x j ∧ y j-b x j ≤ (n x j : ℤ) ∧
        8*binomialRadius (n x j) (y j-b x j).toNat ≤ n x j ∧
        n x j ≤ M ∧ binomialPenalty (n x j) (y j-b x j).toNat ≤ A) :
    (1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι) ≤
      mixtureMass s p (fun x => shiftedBinomialMass (n x) (b x) y) := by
  have hgood := good_intersection s u v p hu hv hp hs hU hV
  have hbound := mixture_lower s (u ∩ v) p
    (fun x => shiftedBinomialMass (n x) (b x) y)
    ((binomialLower M A)^(Fintype.card ι))
    (fun x hx => hu (Finset.mem_inter.mp hx).1) hp
    (fun x _ => shiftedBinomialMass_nonneg (n x) (b x) y)
    (fun x hx => shiftedBinomialMass_lower (n x) (b x) y M A (hcenter x hx))
  exact (mul_le_mul_of_nonneg_right hgood
    (pow_nonneg (binomialLower_pos M A).le _)).trans hbound

/-- A shared finite box of pointwise masses yields the corresponding overlap. -/
theorem box_overlap (s : Finset Ω) (p q : Ω → ℝ) (a : ℝ)
    (hp : ∀ x ∈ s, a ≤ p x) (hq : ∀ x ∈ s, a ≤ q x) :
    (s.card : ℝ)*a ≤ overlapOn s p q := by
  calc
    _ = ∑ _x ∈ s, a := by simp
    _ ≤ _ := Finset.sum_le_sum (fun x hx => le_min (hp x hx) (hq x hx))

/-- Auxiliary overlap inequality for coordinate functions. An arbitrary target-to-count
map need not define a normalized probability law. The genuine experiment theorem
is `shifted_binomial_box_overlap` below. -/
theorem finite_binomial_box_overlap {ι Y : Type*} [Fintype ι]
    (s u₁ v₁ u₂ v₂ : Finset Ω) (box : Finset Y) (p q : Ω → ℝ)
    (n₁ n₂ : Ω → ι → ℕ) (r₁ r₂ : Y → Ω → ι → ℕ) (M : ℕ) (A : ℝ)
    (hu₁ : u₁ ⊆ s) (hv₁ : v₁ ⊆ s) (hu₂ : u₂ ⊆ s) (hv₂ : v₂ ⊆ s)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hp1 : mass s p = 1) (hq1 : mass s q = 1)
    (hU₁ : (3 : ℝ)/4 ≤ mass u₁ p) (hV₁ : (3 : ℝ)/4 ≤ mass v₁ p)
    (hU₂ : (3 : ℝ)/4 ≤ mass u₂ q) (hV₂ : (3 : ℝ)/4 ≤ mass v₂ q)
    (hcenter₁ : ∀ y ∈ box, ∀ x ∈ u₁ ∩ v₁, ∀ j,
      0 < n₁ x j ∧ r₁ y x j ≤ n₁ x j ∧
        8*binomialRadius (n₁ x j) (r₁ y x j) ≤ n₁ x j ∧
        n₁ x j ≤ M ∧ binomialPenalty (n₁ x j) (r₁ y x j) ≤ A)
    (hcenter₂ : ∀ y ∈ box, ∀ x ∈ u₂ ∩ v₂, ∀ j,
      0 < n₂ x j ∧ r₂ y x j ≤ n₂ x j ∧
        8*binomialRadius (n₂ x j) (r₂ y x j) ≤ n₂ x j ∧
        n₂ x j ≤ M ∧ binomialPenalty (n₂ x j) (r₂ y x j) ≤ A) :
    (box.card : ℝ)*((1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι)) ≤
      overlapOn box
        (fun y => mixtureMass s p (fun x => coinKernel (n₁ x) (r₁ y x)))
        (fun y => mixtureMass s q (fun x => coinKernel (n₂ x) (r₂ y x))) := by
  classical
  apply box_overlap
  · intro y hy
    exact finite_smoothing_coordinates s u₁ v₁ p n₁ (r₁ y) M A
      hu₁ hv₁ hp hp1 hU₁ hV₁ (hcenter₁ y hy)
  · intro y hy
    exact finite_smoothing_coordinates s u₂ v₂ q n₂ (r₂ y) M A
      hu₂ hv₂ hq hq1 hU₂ hV₂ (hcenter₂ y hy)

/-- Local overlap for two genuine finite mixture laws on the same integer observations. -/
theorem shifted_binomial_box_overlap {ι : Type*} [Fintype ι]
    (s u₁ v₁ u₂ v₂ : Finset Ω) (box : Finset (ι → ℤ)) (p q : Ω → ℝ)
    (n₁ n₂ : Ω → ι → ℕ) (b₁ b₂ : Ω → ι → ℤ) (M : ℕ) (A : ℝ)
    (hu₁ : u₁ ⊆ s) (hv₁ : v₁ ⊆ s) (hu₂ : u₂ ⊆ s) (hv₂ : v₂ ⊆ s)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hp1 : mass s p = 1) (hq1 : mass s q = 1)
    (hU₁ : (3 : ℝ)/4 ≤ mass u₁ p) (hV₁ : (3 : ℝ)/4 ≤ mass v₁ p)
    (hU₂ : (3 : ℝ)/4 ≤ mass u₂ q) (hV₂ : (3 : ℝ)/4 ≤ mass v₂ q)
    (hcenter₁ : ∀ y ∈ box, ∀ x ∈ u₁ ∩ v₁, ∀ j,
      0 < n₁ x j ∧ 0 ≤ y j-b₁ x j ∧ y j-b₁ x j ≤ (n₁ x j : ℤ) ∧
        8*binomialRadius (n₁ x j) (y j-b₁ x j).toNat ≤ n₁ x j ∧
        n₁ x j ≤ M ∧ binomialPenalty (n₁ x j) (y j-b₁ x j).toNat ≤ A)
    (hcenter₂ : ∀ y ∈ box, ∀ x ∈ u₂ ∩ v₂, ∀ j,
      0 < n₂ x j ∧ 0 ≤ y j-b₂ x j ∧ y j-b₂ x j ≤ (n₂ x j : ℤ) ∧
        8*binomialRadius (n₂ x j) (y j-b₂ x j).toNat ≤ n₂ x j ∧
        n₂ x j ≤ M ∧ binomialPenalty (n₂ x j) (y j-b₂ x j).toNat ≤ A) :
    (box.card : ℝ)*((1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι)) ≤
      overlapOn box
        (fun y => mixtureMass s p (fun x => shiftedBinomialMass (n₁ x) (b₁ x) y))
        (fun y => mixtureMass s q (fun x => shiftedBinomialMass (n₂ x) (b₂ x) y)) := by
  classical
  apply box_overlap
  · intro y hy
    exact finite_smoothing s u₁ v₁ p n₁ b₁ y M A
      hu₁ hv₁ hp hp1 hU₁ hV₁ (hcenter₁ y hy)
  · intro y hy
    exact finite_smoothing s u₂ v₂ q n₂ b₂ y M A
      hu₂ hv₂ hq hq1 hU₂ hV₂ (hcenter₂ y hy)

/-- Pointwise testing bound for arbitrary randomized decisions. -/
theorem test_pointwise {p q t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min p q ≤ p*t + q*(1-t) := by
  by_cases hpq : p ≤ q
  · rw [min_eq_left hpq]
    have h := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr ht1)
    nlinarith
  · have hqp : q ≤ p := le_of_not_ge hpq
    rw [min_eq_right hqp]
    have h := mul_nonneg (sub_nonneg.mpr hqp) ht0
    nlinarith

theorem testing_error_sum (s : Finset Ω) (p q t : Ω → ℝ)
    (ht0 : ∀ x ∈ s, 0 ≤ t x) (ht1 : ∀ x ∈ s, t x ≤ 1) :
    overlapOn s p q ≤ testErrorOn s p q t := by
  exact Finset.sum_le_sum (fun x hx => test_pointwise (ht0 x hx) (ht1 x hx))

/-- A common finite mixing law preserves a weighted overlap lower bound. -/
theorem mixture_overlap_lower {J : Type*} (t : Finset J) (w : J → ℝ)
    (a b : J → ℝ) (δ : ℝ) (hw : ∀ j ∈ t, 0 ≤ w j)
    (ha : ∀ j ∈ t, δ ≤ a j) (hb : ∀ j ∈ t, δ ≤ b j) :
    (∑ j ∈ t, w j)*δ ≤ ∑ j ∈ t, min (w j*a j) (w j*b j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  exact le_min (mul_le_mul_of_nonneg_left (ha j hj) (hw j hj))
    (mul_le_mul_of_nonneg_left (hb j hj) (hw j hj))

/-- Product common submeasures: the ingredient for every fixed number of loci. -/
theorem common_product {J : Type*} (t : Finset J) (p q r : J → ℝ)
    (hr0 : ∀ j ∈ t, 0 ≤ r j) (hrp : ∀ j ∈ t, r j ≤ p j)
    (hrq : ∀ j ∈ t, r j ≤ q j) :
    (∏ j ∈ t, r j) ≤ min (∏ j ∈ t, p j) (∏ j ∈ t, q j) := by
  exact le_min (Finset.prod_le_prod₀ hr0 hrp) (Finset.prod_le_prod₀ hr0 hrq)

/-- Cancellation of the number-of-points and point-mass scales in a common box. -/
theorem scale_cancellation {N b c : ℝ} (hN : 0 < N) :
    (N*b)*(c/N) = b*c := by field_simp [ne_of_gt hN]; ring

end

/- Source module: CountableSmoothing. -/
noncomputable section
open scoped BigOperators Classical

theorem countable_indicator_summable {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (A : Ω → Prop) :
    Summable (fun x => if A x then p x else 0) := by
  classical
  apply Summable.of_nonneg_of_le _ _ hs.summable
  · intro x
    split_ifs
    · exact hp x
    · exact le_rfl
  · intro x
    split_ifs
    · exact le_rfl
    · exact hp x

theorem countable_mass_le_one {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (A : Ω → Prop) :
    countableMass p A ≤ 1 := by
  classical
  rw [← hs.tsum_eq]
  apply (countable_indicator_summable p hp hs A).tsum_le_tsum _ hs.summable
  intro x
  split_ifs
  · exact le_rfl
  · exact hp x

theorem countable_good_intersection {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (U V : Ω → Prop)
    (hU : (3 : ℝ)/4 ≤ countableMass p U)
    (hV : (3 : ℝ)/4 ≤ countableMass p V) :
    (1 : ℝ)/2 ≤ countableMass p (fun x => U x ∧ V x) := by
  classical
  have hUnion := countable_mass_le_one p hp hs (fun x => U x ∨ V x)
  have hu := countable_indicator_summable p hp hs U
  have hv := countable_indicator_summable p hp hs V
  have huv := countable_indicator_summable p hp hs (fun x => U x ∨ V x)
  have hi := countable_indicator_summable p hp hs (fun x => U x ∧ V x)
  have hid : countableMass p (fun x => U x ∨ V x) +
      countableMass p (fun x => U x ∧ V x) = countableMass p U + countableMass p V := by
    unfold countableMass
    rw [← huv.tsum_add hi, ← hu.tsum_add hv]
    apply tsum_congr
    intro x
    by_cases hx : U x <;> by_cases hy : V x <;> simp [hx, hy]
  linarith

theorem countable_shifted_summable {Ω ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) (y : ι → ℤ) :
    Summable (fun x => p x * shiftedBinomialMass (n x) (b x) y) := by
  apply Summable.of_nonneg_of_le _ _ hs.summable
  · intro x
    exact mul_nonneg (hp x) (shiftedBinomialMass_nonneg (n x) (b x) y)
  · intro x
    simpa using mul_le_mul_of_nonneg_left
      (shiftedBinomialMass_le_one (n x) (b x) y) (hp x)

theorem countable_shifted_nonneg {Ω ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) (y : ι → ℤ) :
    0 ≤ countableShiftedMass p n b y := by
  exact tsum_nonneg (fun x => mul_nonneg (hp x)
    (shiftedBinomialMass_nonneg (n x) (b x) y))

/-- The genuine joint experiment is normalized even when revealed histories are unbounded. -/
theorem countable_binomial_latent_normalized {Ω ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (hs : HasSum p 1) (n : Ω → ι → ℕ) :
    (∑' x, ∑ z : BinomialOutcome (n x), p x * binomialOutcomeWeight (n x) z) = 1 := by
  simp_rw [← Finset.mul_sum, binomialOutcomeWeight_normalized, mul_one]
  exact hs.tsum_eq

/-- Each conditional observation law is a genuine normalized, finitely supported law. -/
theorem shiftedBinomialMass_hasSum {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b : ι → ℤ) : HasSum (shiftedBinomialMass n b) 1 := by
  classical
  rw [← shiftedBinomialMass_normalized n b]
  exact hasSum_sum_of_ne_finset_zero (fun y hy => shiftedBinomialMass_zero_outside n b y hy)

/-- The countable mixture is normalized on the actual integer observation space. -/
theorem countable_shifted_normalized {Ω ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) :
    HasSum (countableShiftedMass p n b) 1 := by
  have hrow : ∀ x, HasSum (fun y => p x * shiftedBinomialMass (n x) (b x) y) (p x) := by
    intro x
    simpa only [mul_one] using (shiftedBinomialMass_hasSum (n x) (b x)).mul_left (p x)
  have hjoint : Summable (fun xy : Ω × (ι → ℤ) =>
      p xy.1 * shiftedBinomialMass (n xy.1) (b xy.1) xy.2) := by
    apply (summable_prod_of_nonneg (fun xy => mul_nonneg (hp xy.1)
      (shiftedBinomialMass_nonneg (n xy.1) (b xy.1) xy.2))).2
    refine ⟨fun x => (hrow x).summable, ?_⟩
    exact hs.summable.congr (fun x => (hrow x).tsum_eq.symm)
  have hmix : Summable (countableShiftedMass p n b) := hjoint.prod_symm.prod
  have htotal : (∑' y, countableShiftedMass p n b y) = 1 := by
    unfold countableShiftedMass
    rw [hjoint.tsum_comm]
    calc
      _ = ∑' x, p x := tsum_congr (fun x => (hrow x).tsum_eq)
      _ = 1 := hs.tsum_eq
  simpa only [htotal] using hmix.hasSum

/-- The local lower bound for actual countable mixtures, with no truncation of histories. -/
theorem countable_smoothing {Ω ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) (y : ι → ℤ)
    (U V : Ω → Prop) (M : ℕ) (A : ℝ)
    (hU : (3 : ℝ)/4 ≤ countableMass p U)
    (hV : (3 : ℝ)/4 ≤ countableMass p V)
    (hcenter : ∀ x, U x ∧ V x → ∀ j,
      0 < n x j ∧ 0 ≤ y j-b x j ∧ y j-b x j ≤ (n x j : ℤ) ∧
        8*binomialRadius (n x j) (y j-b x j).toNat ≤ n x j ∧
        n x j ≤ M ∧ binomialPenalty (n x j) (y j-b x j).toNat ≤ A) :
    (1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι) ≤
      countableShiftedMass p n b y := by
  classical
  let c := (binomialLower M A)^(Fintype.card ι)
  have hc : 0 ≤ c := pow_nonneg (binomialLower_pos M A).le _
  have hgood := countable_good_intersection p hp hs U V hU hV
  have hi := countable_indicator_summable p hp hs (fun x => U x ∧ V x)
  have hk := countable_shifted_summable p hp hs n b y
  have hpoint : ∀ x, (if U x ∧ V x then p x else 0)*c ≤
      p x*shiftedBinomialMass (n x) (b x) y := by
    intro x
    by_cases hx : U x ∧ V x
    · simpa only [if_pos hx] using mul_le_mul_of_nonneg_left
        (shiftedBinomialMass_lower (n x) (b x) y M A (hcenter x hx)) (hp x)
    · simp only [if_neg hx, zero_mul]
      exact mul_nonneg (hp x) (shiftedBinomialMass_nonneg (n x) (b x) y)
  calc
    (1 : ℝ)/2*c ≤ countableMass p (fun x => U x ∧ V x)*c :=
      mul_le_mul_of_nonneg_right hgood hc
    _ = ∑' x, (if U x ∧ V x then p x else 0)*c := by
      exact (hi.tsum_mul_right c).symm
    _ ≤ countableShiftedMass p n b y := (hi.mul_right c).tsum_le_tsum hpoint hk

/-- Shared finite observation boxes give positive overlap for two actual unbounded mixtures. -/
theorem countable_shifted_box_overlap {Ω Ξ ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (q : Ξ → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : HasSum p 1) (hq1 : HasSum q 1)
    (n₁ : Ω → ι → ℕ) (n₂ : Ξ → ι → ℕ)
    (b₁ : Ω → ι → ℤ) (b₂ : Ξ → ι → ℤ)
    (U₁ V₁ : Ω → Prop) (U₂ V₂ : Ξ → Prop) (box : Finset (ι → ℤ)) (M : ℕ) (A : ℝ)
    (hU₁ : (3 : ℝ)/4 ≤ countableMass p U₁) (hV₁ : (3 : ℝ)/4 ≤ countableMass p V₁)
    (hU₂ : (3 : ℝ)/4 ≤ countableMass q U₂) (hV₂ : (3 : ℝ)/4 ≤ countableMass q V₂)
    (hcenter₁ : ∀ y ∈ box, ∀ x, U₁ x ∧ V₁ x → ∀ j,
      0 < n₁ x j ∧ 0 ≤ y j-b₁ x j ∧ y j-b₁ x j ≤ (n₁ x j : ℤ) ∧
        8*binomialRadius (n₁ x j) (y j-b₁ x j).toNat ≤ n₁ x j ∧
        n₁ x j ≤ M ∧ binomialPenalty (n₁ x j) (y j-b₁ x j).toNat ≤ A)
    (hcenter₂ : ∀ y ∈ box, ∀ x, U₂ x ∧ V₂ x → ∀ j,
      0 < n₂ x j ∧ 0 ≤ y j-b₂ x j ∧ y j-b₂ x j ≤ (n₂ x j : ℤ) ∧
        8*binomialRadius (n₂ x j) (y j-b₂ x j).toNat ≤ n₂ x j ∧
        n₂ x j ≤ M ∧ binomialPenalty (n₂ x j) (y j-b₂ x j).toNat ≤ A) :
    (box.card : ℝ)*((1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι)) ≤
      overlapOn box (countableShiftedMass p n₁ b₁) (countableShiftedMass q n₂ b₂) := by
  classical
  apply box_overlap
  · intro y hy
    exact countable_smoothing p hp hp1 n₁ b₁ y U₁ V₁ M A
      hU₁ hV₁ (hcenter₁ y hy)
  · intro y hy
    exact countable_smoothing q hq hq1 n₂ b₂ y U₂ V₂ M A
      hU₂ hV₂ (hcenter₂ y hy)

end

end IndelSpectraChallenge
