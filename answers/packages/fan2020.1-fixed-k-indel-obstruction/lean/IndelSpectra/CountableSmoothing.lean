import IndelSpectra.Main

/-!
The binomial smoothing step for unbounded revealed histories.
`HasSum p 1` is explicit: divergent real `tsum`s cannot masquerade as laws.
The same summability argument applies to any countable mixture of
nonnegative, normalized conditional laws.
-/

namespace IndelSpectra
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

/-- Summing out the finite binomial outcomes preserves the total history weight. -/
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
    calc
      (∑' y, countableShiftedMass p n b y) =
          ∑' x, ∑' y, p x * shiftedBinomialMass (n x) (b x) y :=
        Summable.tsum_comm (f := fun x y => p x * shiftedBinomialMass (n x) (b x) y) hjoint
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
  let goodWeight (x : Ω) : ℝ :=
    @ite ℝ (U x ∧ V x) (Classical.propDecidable (U x ∧ V x)) (p x) 0
  have hpoint : ∀ x, goodWeight x * c ≤
      p x * shiftedBinomialMass (n x) (b x) y := by
    intro x
    by_cases hx : U x ∧ V x
    · simpa only [goodWeight, ite_eq_left hx] using mul_le_mul_of_nonneg_left
        (shiftedBinomialMass_lower (n x) (b x) y M A (hcenter x hx)) (hp x)
    · simp only [goodWeight, ite_eq_right hx, zero_mul]
      exact mul_nonneg (hp x) (shiftedBinomialMass_nonneg (n x) (b x) y)
  calc
    (1 : ℝ)/2*c ≤ countableMass p (fun x => U x ∧ V x)*c :=
      mul_le_mul_of_nonneg_right hgood hc
    _ = ∑' x, goodWeight x * c := (hi.tsum_mul_right c).symm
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
end IndelSpectra
