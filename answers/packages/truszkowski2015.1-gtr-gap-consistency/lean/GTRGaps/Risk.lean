import GTRGaps.Sampling

open scoped BigOperators

namespace GTRGaps

attribute [local instance] Classical.propDecidable

theorem mean_pushforward {Ω B : Type*} [Fintype Ω] [Fintype B]
    [DecidableEq B] (w : Ω → ℝ) (f : Ω → B) (g : B → ℝ) :
    mean w (fun ω ↦ g (f ω)) = mean (pushforward f w) g := by
  unfold mean pushforward
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  simp

theorem pushforward_comp {A B D : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq D]
    (f : A → B) (g : B → D) (p : A → ℝ) :
    pushforward g (pushforward f p) = pushforward (g ∘ f) p := by
  funext d
  unfold pushforward
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have he (b : B) :
      (if g b = d then (if f a = b then p a else 0) else 0) =
      (if f a = b then (if g (f a) = d then p a else 0) else 0) := by
    by_cases hab : f a = b
    · subst b
      simp
    · simp [hab]
  simp_rw [he]
  simp [Function.comp_apply]

/-! A joint experiment is permitted arbitrary dependence across categories.
The hypotheses specify each actual raw sample array's iid product marginal.
This is weaker than requiring the whole alignment to be iid. In particular,
one can condition on an arbitrary indel genealogy before applying the theorem.
-/

theorem expected_category_regret
    {Ω C : Type*} [Fintype Ω] [Fintype C]
    {A : C → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
    (n : C → ℕ) (sample : Ω → ∀ c, Fin (n c) → A c)
    {w : Ω → ℝ} {p : ∀ c, A c → ℝ}
    (hp : ∀ c, IsPositiveProbability (p c)) (hn : ∀ c, 0 < n c)
    (hlaw : ∀ c, pushforward (fun ω ↦ sample ω c) w = productWeight (p c)) :
    mean w (fun ω ↦ regret (fun c ↦ (n c : ℝ))
      (fun c ↦ histogram (sample ω c)) p) ≤
      ∑ c, ((Fintype.card (A c) : ℝ) - 1) := by
  simp only [regret]
  rw [mean_sum]
  apply Finset.sum_le_sum
  intro c hc
  rw [mean_pushforward w (fun ω ↦ sample ω c) (fun u ↦ (n c : ℝ) * divergence (histogram u) (p c)), hlaw c]
  simpa only [Fintype.card_fin] using
    expected_saturated_regret (I := Fin (n c)) (hp c) (by simpa using hn c)

theorem finite_markov_bound {Ω : Type*} [Fintype Ω]
    (w Z : Ω → ℝ) (E : Ω → Prop) [DecidablePred E]
    {a b : ℝ} (hw : ∀ ω, 0 ≤ w ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (hE : ∀ ω, E ω → a ≤ Z ω) (hmean : mean w Z ≤ b) :
    a * (∑ ω, if E ω then w ω else 0) ≤ b := by
  calc
    _ = ∑ ω, if E ω then w ω * a else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      split_ifs <;> ring
    _ ≤ mean w Z := by
      apply Finset.sum_le_sum
      intro ω hω
      by_cases he : E ω
      · simpa [he] using mul_le_mul_of_nonneg_left (hE ω he) (hw ω)
      · simpa [he] using mul_nonneg (hw ω) (hZ ω)
    _ ≤ b := hmean

/-! A single global regret controls every pair, so the bound has no union
factor for the number of pairs. `J` can also index other coherent marginals.
-/

theorem simultaneous_marginal_risk
    {Ω C J B : Type*} [Fintype Ω] [Fintype C] [Fintype J] [Fintype B]
    [DecidableEq C] [DecidableEq B]
    {A : C → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
    (n : C → ℕ) (sample : Ω → ∀ c, Fin (n c) → A c)
    (I : J → Finset C) (f : ∀ j c, A c → B)
    {w : Ω → ℝ} {p : ∀ c, A c → ℝ} {q : Ω → ∀ c, A c → ℝ}
    {P : J → B → ℝ} {Q : Ω → J → B → ℝ} {η K ε : ℝ}
    (hw : IsProbability w) (hp : ∀ c, IsPositiveProbability (p c))
    (hq : ∀ ω c, IsPositiveProbability (q ω c))
    (hn : ∀ c, 0 < n c) (hη : 0 ≤ η) (hε : 0 < ε)
    (hK : 0 < K) (hcov : ∀ j, K ≤ ∑ c ∈ I j, (n c : ℝ))
    (hlaw : ∀ c, pushforward (fun ω ↦ sample ω c) w = productWeight (p c))
    (hP : ∀ j c, c ∈ I j → pushforward (f j c) (p c) = P j)
    (hQ : ∀ ω j c, c ∈ I j → pushforward (f j c) (q ω c) = Q ω j)
    (hscore : ∀ ω, score (fun c ↦ (n c : ℝ))
      (fun c ↦ histogram (sample ω c)) p - η ≤
      score (fun c ↦ (n c : ℝ)) (fun c ↦ histogram (sample ω c)) (q ω)) :
    (K * ε ^ 2) * (∑ ω, if (∃ j, ε < l1 (P j) (Q ω j)) then w ω else 0) ≤
      16 * (∑ c, ((Fintype.card (A c) : ℝ) - 1)) + 8 * η := by
  classical
  let Z : Ω → ℝ := fun ω ↦ regret (fun c ↦ (n c : ℝ))
    (fun c ↦ histogram (sample ω c)) p
  have hZ (ω : Ω) : 0 ≤ Z ω := by
    exact regret_nonnegative (fun c ↦ Nat.cast_nonneg _)
      (fun c ↦ histogram_probability _ (by simpa using hn c)) hp
  have hD := expected_category_regret n sample hp hn hlaw
  apply finite_markov_bound w (fun ω ↦ 16 * Z ω + 8 * η)
    (fun ω ↦ ∃ j, ε < l1 (P j) (Q ω j)) hw.1
  · intro ω
    have hz := hZ ω
    positivity
  · intro ω hbad
    obtain ⟨j, hj⟩ := hbad
    have h := covered_marginal_likelihood_bound (I j) (f j)
      (k := fun c ↦ (n c : ℝ)) (r := fun c ↦ histogram (sample ω c))
      (p := p) (q := q ω) (P := P j) (Q := Q ω j) (η := η)
      (fun c ↦ Nat.cast_nonneg _) (fun c ↦ histogram_probability _ (by simpa using hn c))
      hp (hq ω) (hP j) (hQ ω j) (hscore ω)
    have hs : ε ^ 2 ≤ l1 (P j) (Q ω j) ^ 2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hs hK.le
    have h2 := mul_le_mul_of_nonneg_right (hcov j) (sq_nonneg (l1 (P j) (Q ω j)))
    exact le_trans (le_trans h1 h2) h
  · have he : mean w (fun ω ↦ 16 * Z ω + 8 * η) = 16 * mean w Z + 8 * η := by
      simp only [mean, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hw.2]
      simp only [one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    rw [he]
    linarith

theorem risk_tends_to_zero {K η R : ℕ → ℝ} {D ε : ℝ}
    (hK : ∀ n, 0 < K n) (hR : ∀ n, 0 ≤ R n) (hε : 0 < ε)
    (hbound : ∀ n, (K n * ε ^ 2) * R n ≤ 16 * D + 8 * η n)
    (hKlim : Filter.Tendsto K Filter.atTop Filter.atTop)
    (hηlim : Filter.Tendsto (fun n ↦ η n / K n) Filter.atTop (nhds 0)) :
    Filter.Tendsto R Filter.atTop (nhds 0) := by
  let b : ℕ → ℝ := fun n ↦
    (16 * D * (K n)⁻¹ + 8 * (η n / K n)) / ε ^ 2
  have hb : Filter.Tendsto b Filter.atTop (nhds 0) := by
    have hi : Filter.Tendsto (fun n ↦ (K n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hKlim
    simpa only [b, mul_zero, zero_add, zero_div] using
      ((hi.const_mul (16 * D)).add (hηlim.const_mul 8)).div_const (ε ^ 2)
  apply squeeze_zero hR (fun n ↦ ?_) hb
  have hden : 0 < K n * ε ^ 2 := mul_pos (hK n) (sq_pos_of_pos hε)
  have h : R n ≤ (16 * D + 8 * η n) / (K n * ε ^ 2) :=
    (le_div_iff₀ hden).2 (by simpa only [mul_comm] using hbound n)
  have he : (16 * D + 8 * η n) / (K n * ε ^ 2) = b n := by
    dsimp [b]
    field_simp [ne_of_gt (hK n), ne_of_gt hε] <;> ring
  rwa [he] at h

end GTRGaps
