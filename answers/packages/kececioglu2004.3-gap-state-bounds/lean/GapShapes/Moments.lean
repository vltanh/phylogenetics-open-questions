module

public import Mathlib

@[expose] public section

/-!
# Finite exponential moments and nonempty random alignment columns

All probabilities below are explicit finite weighted sums.  In particular, the
column law is the independent Bernoulli law conditioned on not being all gaps;
the row events of this conditioned law are not assumed independent.

This file is a source-reviewed Lean draft.  It has not been compiled.
-/

open scoped BigOperators

noncomputable section

namespace GapShapes

/-- A probability law on a finite sample space, with real-valued weights. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω, weight ω = 1

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

def expect (μ : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, μ.weight ω * f ω

theorem expect_const (μ : FiniteLaw Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, μ.weight_sum, one_mul]

theorem expect_nonneg (μ : FiniteLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ μ.expect f := by
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (μ.weight_nonneg ω) (hf ω)

noncomputable def eventMass (μ : FiniteLaw Ω) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if P ω then μ.weight ω else 0

theorem eventMass_nonneg (μ : FiniteLaw Ω) (P : Ω → Prop) :
    0 ≤ μ.eventMass P := by
  classical
  unfold eventMass
  exact Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact μ.weight_nonneg ω
    · exact le_rfl

theorem expect_mono (μ : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : μ.expect f ≤ μ.expect g := by
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (h ω) (μ.weight_nonneg ω)

theorem expect_const_mul (μ : FiniteLaw Ω) (a : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => a * f ω) = a * μ.expect f := by
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem eventMass_congr (μ : FiniteLaw Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω ↔ Q ω) : μ.eventMass P = μ.eventMass Q := by
  classical
  simp only [eventMass]
  apply Finset.sum_congr rfl
  intro ω _
  rw [h ω]

/-- Two independently sampled finite laws. -/
def prod {Ξ : Type*} [Fintype Ξ] (μ : FiniteLaw Ω) (ν : FiniteLaw Ξ) :
    FiniteLaw (Ω × Ξ) where
  weight ω := μ.weight ω.1 * ν.weight ω.2
  weight_nonneg ω := mul_nonneg (μ.weight_nonneg ω.1) (ν.weight_nonneg ω.2)
  weight_sum := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ μ.weight_sum
    apply Finset.sum_congr rfl
    intro ω _
    change (∑ ξ, μ.weight ω * ν.weight ξ) = μ.weight ω
    rw [← Finset.mul_sum, ν.weight_sum, mul_one]

theorem expect_prod {Ξ : Type*} [Fintype Ξ] (μ : FiniteLaw Ω)
    (ν : FiniteLaw Ξ) (f : Ω → ℝ) (g : Ξ → ℝ) :
    (μ.prod ν).expect (fun ω => f ω.1 * g ω.2) = μ.expect f * ν.expect g := by
  simp only [expect, prod, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro ξ _
  ring

end FiniteLaw

/-- The elementary probability-generating-function expansion over subsets. -/
theorem subset_power_expansion {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (z : ℝ) :
    (∑ S : Finset α, if S ⊆ B then z ^ S.card else 0) =
      (1 + z) ^ B.card := by
  classical
  have hfilter : (Finset.univ.filter fun S : Finset α => S ⊆ B) =
      B.powerset := by
    ext S
    simp
  rw [← Finset.sum_filter, hfilter]
  simpa [add_comm] using (Finset.sum_pow_mul_eq_add_pow z (1 : ℝ) B)

/-- Expand the moment into joint event masses, without assuming independence. -/
theorem moment_expansion {Ω α : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq α] (μ : FiniteLaw Ω) (missing : Ω → Finset α) (t : ℝ) :
    μ.expect (fun ω => t ^ (missing ω).card) =
      ∑ S : Finset α, (t - 1) ^ S.card *
        μ.eventMass (fun ω => S ⊆ missing ω) := by
  classical
  have hexp (ω : Ω) : t ^ (missing ω).card =
      ∑ S : Finset α, if S ⊆ missing ω then (t - 1) ^ S.card else 0 := by
    simpa using (subset_power_expansion (missing ω) (t - 1)).symm
  simp only [FiniteLaw.expect]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp only [FiniteLaw.eventMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : S ⊆ missing ω
  · simp [h, mul_comm]
  · simp [h]

/-- Joint subset tails imply the binomial moment bound.  No independence of
the individual row events is a hypothesis. -/
theorem subset_tail_moment {Ω α : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq α] (μ : FiniteLaw Ω) (missing : Ω → Finset α)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u)
    (htail : ∀ S : Finset α,
      μ.eventMass (fun ω => S ⊆ missing ω) ≤ u ^ S.card) :
    μ.expect (fun ω => t ^ (missing ω).card) ≤
      (1 + (t - 1) * u) ^ Fintype.card α := by
  classical
  rw [moment_expansion]
  calc
    (∑ S : Finset α, (t - 1) ^ S.card *
        μ.eventMass (fun ω => S ⊆ missing ω)) ≤
        ∑ S : Finset α, ((t - 1) * u) ^ S.card := by
      apply Finset.sum_le_sum
      intro S _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (htail S)
        (pow_nonneg (sub_nonneg.mpr ht) _)
    _ = (1 + (t - 1) * u) ^ Fintype.card α := by
      simpa using (subset_power_expansion (Finset.univ : Finset α)
        ((t - 1) * u))

/-- A deterministic recent-window bound transfers the preceding moment bound
to the number of distinct positive last-letter positions. -/
theorem window_moment {Ω α : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq α] (μ : FiniteLaw Ω) (missing : Ω → Finset α)
    (r : Ω → ℕ) (L : ℕ) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u)
    (hwindow : ∀ ω, r ω ≤ L + (missing ω).card)
    (htail : ∀ S : Finset α,
      μ.eventMass (fun ω => S ⊆ missing ω) ≤ u ^ S.card) :
    μ.expect (fun ω => t ^ r ω) ≤
      t ^ L * (1 + (t - 1) * u) ^ Fintype.card α := by
  calc
    μ.expect (fun ω => t ^ r ω) ≤
        μ.expect (fun ω => t ^ (L + (missing ω).card)) :=
      μ.expect_mono fun ω => pow_le_pow_right₀ ht (hwindow ω)
    _ = t ^ L * μ.expect (fun ω => t ^ (missing ω).card) := by
      simp_rw [pow_add]
      exact μ.expect_const_mul _ _
    _ ≤ t ^ L * (1 + (t - 1) * u) ^ Fintype.card α :=
      mul_le_mul_of_nonneg_left (subset_tail_moment μ missing ht hu htail)
        (pow_nonneg (by linarith) _)

/-- A finite certificate removes the binomial factor's row-count dependence. -/
theorem binomial_bound_exp (k : ℕ) {b u : ℝ}
    (hb : 1 ≤ b) (hu : 0 ≤ u) (hku : (k : ℝ) * u ≤ 1) :
    (1 + (b - 1) * u) ^ k ≤ Real.exp (b - 1) := by
  have hb0 : 0 ≤ b - 1 := sub_nonneg.mpr hb
  have hbase : 0 ≤ 1 + (b - 1) * u := by positivity
  have hexp : 1 + (b - 1) * u ≤ Real.exp ((b - 1) * u) := by
    simpa [add_comm] using Real.add_one_le_exp ((b - 1) * u)
  calc
    (1 + (b - 1) * u) ^ k ≤ (Real.exp ((b - 1) * u)) ^ k :=
      pow_le_pow_left₀ hbase hexp k
    _ = Real.exp ((k : ℝ) * ((b - 1) * u)) :=
      (Real.exp_natCast_mul k ((b - 1) * u)).symm
    _ ≤ Real.exp (b - 1) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hku (sub_nonneg.mpr hb)
      nlinarith

/-- The dyadic choice `L=h*t` is certified without logarithms. -/
theorem dyadic_tail_certificate (k h t : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hhalf : q ^ h ≤ (1 / 2 : ℝ)) (hkt : k ≤ 2 ^ t) :
    (k : ℝ) * q ^ (h * t) ≤ 1 := by
  have hkcast : (k : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hkt
  have hpow : q ^ (h * t) ≤ (1 / 2 : ℝ) ^ t := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hq h) hhalf t
  calc
    (k : ℝ) * q ^ (h * t) ≤ (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t :=
      mul_le_mul hkcast hpow (pow_nonneg hq _) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

theorem window_moment_exp {Ω α : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq α] (μ : FiniteLaw Ω) (missing : Ω → Finset α)
    (r : Ω → ℕ) (L : ℕ) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u)
    (hwindow : ∀ ω, r ω ≤ L + (missing ω).card)
    (htail : ∀ S : Finset α,
      μ.eventMass (fun ω => S ⊆ missing ω) ≤ u ^ S.card)
    (hku : (Fintype.card α : ℝ) * u ≤ 1) :
    μ.expect (fun ω => t ^ r ω) ≤ t ^ L * Real.exp (t - 1) := by
  exact (window_moment μ missing r L ht hu hwindow htail).trans
    (mul_le_mul_of_nonneg_left (binomial_bound_exp _ ht hu hku)
      (pow_nonneg (by linarith) _))

/-! ## Explicit conditioning and independent finite products -/

theorem sum_remove_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : Ω → ℝ) (a : Ω) :
    (∑ ω, if ω = a then 0 else f ω) = (∑ ω, f ω) - f a := by
  calc
    (∑ ω, if ω = a then 0 else f ω) =
        ∑ ω, (f ω - if ω = a then f a else 0) := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : ω = a <;> simp [h]
    _ = (∑ ω, f ω) - f a := by simp [Finset.sum_sub_distrib]

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Condition a finite law on avoiding one outcome. -/
noncomputable def exclude (μ : FiniteLaw Ω) (a : Ω)
    (ha : μ.weight a < 1) : FiniteLaw Ω where
  weight ω := if ω = a then 0 else μ.weight ω / (1 - μ.weight a)
  weight_nonneg ω := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (μ.weight_nonneg ω) (by linarith)
  weight_sum := by
    have hden : 1 - μ.weight a ≠ 0 := by linarith
    calc
      (∑ ω, if ω = a then 0 else μ.weight ω / (1 - μ.weight a)) =
          (∑ ω, if ω = a then 0 else μ.weight ω) / (1 - μ.weight a) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : ω = a <;> simp [h]
      _ = 1 := by rw [sum_remove_one, μ.weight_sum, div_self hden]

/-- Conditioning subtracts the excluded atom from an event containing it. -/
theorem exclude_eventMass (μ : FiniteLaw Ω) (a : Ω)
    (ha : μ.weight a < 1) (P : Ω → Prop) (hPa : P a) :
    (μ.exclude a ha).eventMass P =
      (μ.eventMass P - μ.weight a) / (1 - μ.weight a) := by
  classical
  unfold eventMass
  change (∑ ω, if P ω then
      (if ω = a then 0 else μ.weight ω / (1 - μ.weight a)) else 0) = _
  calc
    (∑ ω, if P ω then
        (if ω = a then 0 else μ.weight ω / (1 - μ.weight a)) else 0) =
        (∑ ω, if ω = a then 0 else (if P ω then μ.weight ω else 0)) /
          (1 - μ.weight a) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : ω = a <;> by_cases hp : P ω <;> simp [h, hp]
    _ = ((∑ ω, if P ω then μ.weight ω else 0) - μ.weight a) /
          (1 - μ.weight a) := by
      rw [sum_remove_one]
      simp [hPa]

/-- An explicit product of `L` copies of a finite law. -/
noncomputable def iid (μ : FiniteLaw Ω) (L : ℕ) : FiniteLaw (Fin L → Ω) where
  weight ω := ∏ ℓ, μ.weight (ω ℓ)
  weight_nonneg ω := Finset.prod_nonneg fun ℓ _ => μ.weight_nonneg (ω ℓ)
  weight_sum := by
    rw [← Fintype.sum_pow]
    simp [μ.weight_sum]

end FiniteLaw

private theorem product_indicator {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (P : ι → Prop) [DecidablePred P] [Decidable (∀ i, P i)] :
    (∏ i, if P i then f i else 0) =
      if ∀ i, P i then ∏ i, f i else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- An event required in every independent column has the expected power law. -/
theorem iid_eventMass (μ : FiniteLaw Ω) (L : ℕ) (P : Ω → Prop) :
    (μ.iid L).eventMass (fun ω => ∀ ℓ, P (ω ℓ)) = (μ.eventMass P) ^ L := by
  classical
  unfold eventMass
  trans (∑ ω : Fin L → Ω,
    if ∀ ℓ, P (ω ℓ) then ∏ ℓ, μ.weight (ω ℓ) else 0)
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> rfl
  calc
    (∑ ω : Fin L → Ω,
        if ∀ ℓ, P (ω ℓ) then ∏ ℓ, μ.weight (ω ℓ) else 0) =
        ∑ ω : Fin L → Ω, ∏ ℓ, if P (ω ℓ) then μ.weight (ω ℓ) else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      exact (product_indicator (fun ℓ => μ.weight (ω ℓ))
        (fun ℓ => P (ω ℓ))).symm
    _ = (∑ ω, if P ω then μ.weight ω else 0) ^ L :=
      (Fintype.sum_pow (fun ω => if P ω then μ.weight ω else 0) L).symm

/-- A designated subset of columns has the same product law; no independence
claim about rows is used. -/
theorem iid_restricted_eventMass (μ : FiniteLaw Ω) (N : ℕ)
    (I : Finset (Fin N)) (P : Ω → Prop) :
    (μ.iid N).eventMass (fun ω => ∀ ℓ ∈ I, P (ω ℓ)) =
      (μ.eventMass P) ^ I.card := by
  classical
  let f : Fin N → Ω → ℝ := fun ℓ ω =>
    if ℓ ∈ I → P ω then μ.weight ω else 0
  have hprod (ω : Fin N → Ω) : (∏ ℓ, f ℓ (ω ℓ)) =
      if ∀ ℓ ∈ I, P (ω ℓ) then ∏ ℓ, μ.weight (ω ℓ) else 0 := by
    exact product_indicator (fun ℓ => μ.weight (ω ℓ))
      (fun ℓ => ℓ ∈ I → P (ω ℓ))
  have hsum (ℓ : Fin N) : (∑ ω, f ℓ ω) =
      if ℓ ∈ I then μ.eventMass P else 1 := by
    by_cases hi : ℓ ∈ I
    · simp [f, hi, eventMass]
    · simp [f, hi, μ.weight_sum]
  trans (∑ ω : Fin N → Ω,
    if ∀ ℓ ∈ I, P (ω ℓ) then ∏ ℓ, μ.weight (ω ℓ) else 0)
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> rfl
  calc
    (∑ ω : Fin N → Ω,
        if ∀ ℓ ∈ I, P (ω ℓ) then ∏ ℓ, μ.weight (ω ℓ) else 0) =
        ∑ ω : Fin N → Ω, ∏ ℓ, f ℓ (ω ℓ) := by
      apply Finset.sum_congr rfl
      intro ω _
      exact (hprod ω).symm
    _ = ∏ ℓ, ∑ ω, f ℓ ω := (Fintype.prod_sum f).symm
    _ = ∏ ℓ, if ℓ ∈ I then μ.eventMass P else 1 := by simp_rw [hsum]
    _ = (μ.eventMass P) ^ I.card := by rw [Finset.prod_ite_mem_eq]; simp

end FiniteLaw

/-! ## Bernoulli columns conditioned to contain a letter -/

/-- `true` means a gap; `false` means a letter. -/
abbrev GapColumn (k : ℕ) := Fin k → Bool

def allGapColumn (k : ℕ) : GapColumn k := fun _ => true

def bernoulliWeight (k : ℕ) (q : ℝ) (c : GapColumn k) : ℝ :=
  ∏ i, if c i = true then q else 1 - q

theorem bernoulliWeight_allGap (k : ℕ) (q : ℝ) :
    bernoulliWeight k q (allGapColumn k) = q ^ k := by
  simp [bernoulliWeight, allGapColumn]

theorem bernoulliWeight_sum (k : ℕ) (q : ℝ) :
    (∑ c : GapColumn k, bernoulliWeight k q c) = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun _ : Fin k => fun b : Bool => if b = true then q else 1 - q)]
  simp

/-- The unconditioned independent Bernoulli law in one column. -/
noncomputable def bernoulliLaw (k : ℕ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw (GapColumn k) where
  weight := bernoulliWeight k q
  weight_nonneg c := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact hq0
    · exact sub_nonneg.mpr hq1
  weight_sum := bernoulliWeight_sum k q

/-- The probability that every designated row is a gap in one unconditioned
column is computed by an explicit product-of-sums expansion. -/
theorem bernoulli_joint_gap (k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset (Fin k)) :
    (bernoulliLaw k q hq0 hq1).eventMass
      (fun c => ∀ i ∈ S, c i = true) = q ^ S.card := by
  classical
  let f : Fin k → Bool → ℝ := fun i b =>
    if i ∈ S → b = true then (if b = true then q else 1 - q) else 0
  have hprod (c : GapColumn k) : (∏ i, f i (c i)) =
      if ∀ i ∈ S, c i = true then bernoulliWeight k q c else 0 := by
    exact product_indicator (fun i => if c i = true then q else 1 - q)
      (fun i => i ∈ S → c i = true)
  have hsum (i : Fin k) : (∑ b : Bool, f i b) = if i ∈ S then q else 1 := by
    by_cases hi : i ∈ S <;> simp [f, hi]
  trans (∑ c : GapColumn k,
    if ∀ i ∈ S, c i = true then bernoulliWeight k q c else 0)
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> rfl
  calc
    (∑ c : GapColumn k,
        if ∀ i ∈ S, c i = true then bernoulliWeight k q c else 0) =
        ∑ c : GapColumn k, ∏ i, f i (c i) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (hprod c).symm
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = ∏ i, if i ∈ S then q else 1 := by simp_rw [hsum]
    _ = q ^ S.card := by rw [Finset.prod_ite_mem_eq]; simp

/-- The normalizing constant is positive for at least one row and `q < 1`. -/
theorem nonempty_column_denominator_pos (k : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < 1 - q ^ k := by
  have hp : q ^ k < 1 := pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt hk)
  linarith

/-- The valid-column law excludes the all-gap column. -/
noncomputable def nonemptyColumnLaw (k : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : FiniteLaw (GapColumn k) :=
  (bernoulliLaw k q hq0 hq1.le).exclude (allGapColumn k) (by
    change bernoulliWeight k q (allGapColumn k) < 1
    rw [bernoulliWeight_allGap]
    exact pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt hk))

theorem nonemptyColumnLaw_allGap (k : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (nonemptyColumnLaw k hk q hq0 hq1).weight (allGapColumn k) = 0 := by
  simp [nonemptyColumnLaw, FiniteLaw.exclude]

/-- Exact joint gap probability after conditioning on a nonempty column. -/
theorem nonempty_column_joint_exact (k : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (S : Finset (Fin k)) :
    (nonemptyColumnLaw k hk q hq0 hq1).eventMass
      (fun c => ∀ i ∈ S, c i = true) =
        (q ^ S.card - q ^ k) / (1 - q ^ k) := by
  unfold nonemptyColumnLaw
  rw [FiniteLaw.exclude_eventMass]
  · rw [bernoulli_joint_gap]
    change (q ^ S.card - bernoulliWeight k q (allGapColumn k)) /
      (1 - bernoulliWeight k q (allGapColumn k)) = _
    rw [bernoulliWeight_allGap]
  · intro i _
    rfl

/-- Conditioning out the all-gap column can only reduce a joint gap event. -/
theorem conditioned_joint_le (k : ℕ) (hk : 0 < k) (j : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (q ^ j - q ^ k) / (1 - q ^ k) ≤ q ^ j := by
  apply (div_le_iff₀ (nonempty_column_denominator_pos k hk q hq0 hq1)).2
  have hj : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hprod : q ^ k * q ^ j ≤ q ^ k :=
    mul_le_of_le_one_right (pow_nonneg hq0 _) hj
  nlinarith

theorem nonempty_column_joint_le (k : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (S : Finset (Fin k)) :
    (nonemptyColumnLaw k hk q hq0 hq1).eventMass
      (fun c => ∀ i ∈ S, c i = true) ≤ q ^ S.card := by
  rw [nonempty_column_joint_exact]
  exact conditioned_joint_le k hk S.card q hq0 hq1

/-- Rows with no letter in the `L` columns of a window. -/
noncomputable def missingRows {k L : ℕ} (ω : Fin L → GapColumn k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => ∀ ℓ, ω ℓ i = true

theorem subset_missingRows_iff {k L : ℕ} (ω : Fin L → GapColumn k)
    (S : Finset (Fin k)) :
    S ⊆ missingRows ω ↔ ∀ ℓ, ∀ i ∈ S, ω ℓ i = true := by
  classical
  constructor
  · intro h ℓ i hi
    exact (Finset.mem_filter.mp (h hi)).2 ℓ
  · intro h i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun ℓ => h ℓ i hi⟩

/-- Exact subset tail in an explicit window of independent nonempty columns. -/
theorem nonempty_window_joint_exact (k L : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (S : Finset (Fin k)) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid L).eventMass
      (fun ω => S ⊆ missingRows ω) =
        ((q ^ S.card - q ^ k) / (1 - q ^ k)) ^ L := by
  rw [FiniteLaw.eventMass_congr _ (fun ω => subset_missingRows_iff ω S),
    FiniteLaw.iid_eventMass (nonemptyColumnLaw k hk q hq0 hq1) L (fun c => ∀ i ∈ S, c i = true), nonempty_column_joint_exact]

/-- The finite conditional-column model supplies the joint-tail hypothesis
used by the moment theorem. -/
theorem nonempty_window_joint_le (k L : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (S : Finset (Fin k)) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid L).eventMass
      (fun ω => S ⊆ missingRows ω) ≤ (q ^ L) ^ S.card := by
  rw [FiniteLaw.eventMass_congr _ (fun ω => subset_missingRows_iff ω S),
    FiniteLaw.iid_eventMass (nonemptyColumnLaw k hk q hq0 hq1) L (fun c => ∀ i ∈ S, c i = true)]
  calc
    ((nonemptyColumnLaw k hk q hq0 hq1).eventMass
        (fun c => ∀ i ∈ S, c i = true)) ^ L ≤ (q ^ S.card) ^ L :=
      pow_le_pow_left₀
        (FiniteLaw.eventMass_nonneg _ _)
        (nonempty_column_joint_le k hk q hq0 hq1 S) L
    _ = (q ^ L) ^ S.card := by simp only [← pow_mul, Nat.mul_comm]

/-- Exponential moments for the number of rows absent throughout a valid
random window. -/
theorem nonempty_window_moment (k L : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) {t : ℝ} (ht : 1 ≤ t) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid L).expect
      (fun ω => t ^ (missingRows ω).card) ≤
        (1 + (t - 1) * q ^ L) ^ k := by
  simpa using subset_tail_moment
    ((nonemptyColumnLaw k hk q hq0 hq1).iid L) missingRows ht
    (pow_nonneg hq0 L) (nonempty_window_joint_le k L hk q hq0 hq1)

/-! ## Windows inside a longer prefix -/

/-- Rows with no letter in a specified set of columns of a complete prefix. -/
def missingOn {k N : ℕ} (I : Finset (Fin N))
    (ω : Fin N → GapColumn k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => ∀ ℓ ∈ I, ω ℓ i = true

theorem subset_missingOn_iff {k N : ℕ} (I : Finset (Fin N))
    (ω : Fin N → GapColumn k) (S : Finset (Fin k)) :
    S ⊆ missingOn I ω ↔ ∀ ℓ ∈ I, ∀ i ∈ S, ω ℓ i = true := by
  classical
  constructor
  · intro h ℓ hℓ i hi
    exact (Finset.mem_filter.mp (h hi)).2 ℓ hℓ
  · intro h i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, fun ℓ hℓ => h ℓ hℓ i hi⟩

theorem nonempty_prefix_joint_exact (k N : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (I : Finset (Fin N))
    (S : Finset (Fin k)) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid N).eventMass
      (fun ω => S ⊆ missingOn I ω) =
        ((q ^ S.card - q ^ k) / (1 - q ^ k)) ^ I.card := by
  rw [FiniteLaw.eventMass_congr _ (fun ω => subset_missingOn_iff I ω S),
    FiniteLaw.iid_restricted_eventMass (nonemptyColumnLaw k hk q hq0 hq1) N I (fun c => ∀ i ∈ S, c i = true), nonempty_column_joint_exact]

theorem nonempty_prefix_joint_le (k N : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (I : Finset (Fin N))
    (S : Finset (Fin k)) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid N).eventMass
      (fun ω => S ⊆ missingOn I ω) ≤ (q ^ I.card) ^ S.card := by
  rw [FiniteLaw.eventMass_congr _ (fun ω => subset_missingOn_iff I ω S),
    FiniteLaw.iid_restricted_eventMass (nonemptyColumnLaw k hk q hq0 hq1) N I (fun c => ∀ i ∈ S, c i = true)]
  calc
    ((nonemptyColumnLaw k hk q hq0 hq1).eventMass
        (fun c => ∀ i ∈ S, c i = true)) ^ I.card ≤
        (q ^ S.card) ^ I.card :=
      pow_le_pow_left₀ (FiniteLaw.eventMass_nonneg _ _)
        (nonempty_column_joint_le k hk q hq0 hq1 S) I.card
    _ = (q ^ I.card) ^ S.card := by simp only [← pow_mul, Nat.mul_comm]

/-- The literal finite-column law satisfies a window bound for any statistic
whose deterministic count is at most the window size plus its missing rows. -/
theorem nonempty_prefix_moment (k N : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (I : Finset (Fin N))
    (r : (Fin N → GapColumn k) → ℕ) {t : ℝ} (ht : 1 ≤ t)
    (hwindow : ∀ ω, r ω ≤ I.card + (missingOn I ω).card) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid N).expect (fun ω => t ^ r ω) ≤
      t ^ I.card * (1 + (t - 1) * q ^ I.card) ^ k := by
  simpa using window_moment
    ((nonemptyColumnLaw k hk q hq0 hq1).iid N) (missingOn I) r I.card
    ht (pow_nonneg hq0 I.card) hwindow
    (nonempty_prefix_joint_le k N hk q hq0 hq1 I)

/-! ## Literal last-letter indices of a random prefix -/

/-- Last occupied column, with columns numbered `1,...,N`; zero means the row
has not yet contained a letter. -/
def lastColumn {k N : ℕ} (ω : Fin N → GapColumn k) (i : Fin k) : ℕ :=
  Finset.univ.sup fun ℓ : Fin N => if ω ℓ i = false then ℓ.val + 1 else 0

theorem lastColumn_bounded {k N : ℕ} (ω : Fin N → GapColumn k) (i : Fin k) :
    lastColumn ω i ≤ N := by
  apply Finset.sup_le
  intro ℓ _
  have hℓ := ℓ.isLt
  split_ifs <;> omega

/-- The final `L` columns; when `L>N` this is the whole prefix. -/
def suffixIndices (N L : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun ℓ => N - L ≤ ℓ.val

theorem suffixIndices_card (N L : ℕ) (hL : L ≤ N) :
    (suffixIndices N L).card = L := by
  have himage : (suffixIndices N L).image Fin.val = Finset.Ico (N - L) N := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨ℓ, hℓ, rfl⟩
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hℓ).2, ℓ.isLt⟩
    · intro hj
      rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
      exact Finset.mem_image.mpr
        ⟨⟨j, hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩, rfl⟩
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
  omega

/-- A row's last occupied index is old exactly when the entire recent window
contains gaps in that row. -/
theorem lastColumn_le_iff {k N : ℕ} (ω : Fin N → GapColumn k)
    (i : Fin k) (L : ℕ) :
    lastColumn ω i ≤ N - L ↔ i ∈ missingOn (suffixIndices N L) ω := by
  classical
  constructor
  · intro hlast
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    intro ℓ hℓ
    have hrecent : N - L ≤ ℓ.val := (Finset.mem_filter.mp hℓ).2
    have hle : (if ω ℓ i = false then ℓ.val + 1 else 0) ≤ N - L :=
      (Finset.le_sup (Finset.mem_univ ℓ)).trans hlast
    cases hgap : ω ℓ i with
    | false => simp [hgap] at hle; omega
    | true => rfl
  · intro hmissing
    have hall := (Finset.mem_filter.mp hmissing).2
    apply Finset.sup_le
    intro ℓ _
    by_cases hrecent : N - L ≤ ℓ.val
    · have hgap := hall ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrecent⟩)
      simp [hgap]
    · split_ifs <;> omega

end GapShapes
