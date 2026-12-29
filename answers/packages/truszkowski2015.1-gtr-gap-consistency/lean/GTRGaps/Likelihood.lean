import GTRGaps.Defs

open scoped BigOperators

namespace GTRGaps

noncomputable def l1 {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, |p a - q a|

noncomputable def pushforward {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a, if f a = b then p a else 0

theorem divergence_eq_score_difference
    {C : Type*} [Fintype C] {A : C → Type*} [∀ c, Fintype (A c)]
    (k : C → ℝ) (r p q : ∀ c, A c → ℝ) :
    regret k r q - regret k r p = score k r p - score k r q := by
  simp only [regret, divergence, score, mul_sub, Finset.sum_sub_distrib]
  ring

theorem scalar_entropy_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    2 * p - 2 * Real.sqrt p * Real.sqrt q ≤ p * (Real.log p - Real.log q) := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · simp [← hp0]
  · have ha := Real.sqrt_pos.2 hp0
    have hb := Real.sqrt_pos.2 hq
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha),
      Real.log_sqrt hq.le, Real.log_sqrt hp] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hp
    have hcancel : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
      have hs := Real.sq_sqrt hp
      calc
        _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt q / Real.sqrt p) := by
          congr 1
          nlinarith
        _ = _ := by field_simp [ne_of_gt ha] <;> ring
    rw [mul_sub p _ 1, mul_one, hcancel] at hm
    nlinarith

theorem hellinger_le_divergence {A : Type*} [Fintype A]
    {p q : A → ℝ} (hp : IsProbability p) (hq : IsPositiveProbability q) :
    (∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2) ≤ divergence p q := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ ↦ scalar_entropy_lower (hp.1 a) (hq.1 a))
  have he : (∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2) =
      ∑ a, (2 * p a - 2 * Real.sqrt (p a) * Real.sqrt (q a)) := by
    calc
      _ = ∑ a, (p a + q a - 2 * Real.sqrt (p a) * Real.sqrt (q a)) := by
        apply Finset.sum_congr rfl
        intro a ha
        nlinarith [Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hq.1 a).le]
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp.2, hq.2]
        ring
  rw [he]
  exact hs

theorem divergence_nonnegative {A : Type*} [Fintype A]
    {p q : A → ℝ} (hp : IsProbability p) (hq : IsPositiveProbability q) :
    0 ≤ divergence p q :=
  le_trans (Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (hellinger_le_divergence hp hq)

theorem l1_sq_le_four_divergence {A : Type*} [Fintype A]
    {p q : A → ℝ} (hp : IsProbability p) (hq : IsPositiveProbability q) :
    l1 p q ^ 2 ≤ 4 * divergence p q := by
  let u : A → ℝ := fun a ↦ |Real.sqrt (p a) - Real.sqrt (q a)|
  let v : A → ℝ := fun a ↦ Real.sqrt (p a) + Real.sqrt (q a)
  have huv : ∑ a, u a * v a = l1 p q := by
    apply Finset.sum_congr rfl
    intro a ha
    change |Real.sqrt (p a) - Real.sqrt (q a)| *
      (Real.sqrt (p a) + Real.sqrt (q a)) = |p a - q a|
    have hv : 0 ≤ Real.sqrt (p a) + Real.sqrt (q a) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg hv, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hq.1 a).le]
  have hv : ∑ a, v a ^ 2 ≤ 4 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
      show v a ^ 2 ≤ 2 * (p a + q a) by
        dsimp [v]
        nlinarith [sq_nonneg (Real.sqrt (p a) - Real.sqrt (q a)),
          Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hq.1 a).le])
    norm_num only [← Finset.mul_sum, Finset.sum_add_distrib, hp.2, hq.2] at h
    exact h
  have hu : (∑ a, u a ^ 2) ≤ divergence p q := by
    simpa only [u, sq_abs] using hellinger_le_divergence hp hq
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [huv] at hc
  have hnon : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hv hnon
  nlinarith

theorem l1_triangle {A : Type*} [Fintype A] (p r q : A → ℝ) :
    l1 p q ≤ l1 p r + l1 r q := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by
    simpa only [sub_add_sub_cancel] using abs_add_le (p a - r a) (r a - q a)

theorem l1_comm {A : Type*} [Fintype A] (p q : A → ℝ) : l1 p q = l1 q p := by
  unfold l1
  apply Finset.sum_congr rfl
  intro a ha
  exact abs_sub_comm _ _

theorem l1_pushforward_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) (p q : A → ℝ) :
    l1 (pushforward f p) (pushforward f q) ≤ l1 p q := by
  calc
    _ = ∑ b, |∑ a, if f a = b then p a - q a else 0| := by
      unfold l1 pushforward
      congr 1
      ext b
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ ≤ ∑ b, ∑ a, if f a = b then |p a - q a| else 0 := by
      apply Finset.sum_le_sum
      intro b hb
      simpa only [abs_ite, abs_zero] using
        Finset.abs_sum_le_sum_abs (fun a ↦ if f a = b then p a - q a else 0) Finset.univ
    _ = l1 p q := by
      rw [Finset.sum_comm]
      simp [l1]

theorem two_model_l1_bound {A : Type*} [Fintype A]
    {r p q : A → ℝ} (hr : IsProbability r)
    (hp : IsPositiveProbability p) (hq : IsPositiveProbability q) :
    l1 p q ^ 2 ≤ 8 * (divergence r p + divergence r q) := by
  have htri := l1_triangle p r q
  rw [l1_comm p r] at htri
  have ha := l1_sq_le_four_divergence hr hp
  have hb := l1_sq_le_four_divergence hr hq
  have hn : 0 ≤ l1 p q := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  have hn' : 0 ≤ l1 r p + l1 r q := add_nonneg
    (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)
  have hs := mul_self_le_mul_self hn htri
  nlinarith [sq_nonneg (l1 r p - l1 r q)]

theorem regret_nonnegative {C : Type*} [Fintype C]
    {A : C → Type*} [∀ c, Fintype (A c)]
    {k : C → ℝ} {r p : ∀ c, A c → ℝ}
    (hk : ∀ c, 0 ≤ k c) (hr : ∀ c, IsProbability (r c))
    (hp : ∀ c, IsPositiveProbability (p c)) : 0 ≤ regret k r p := by
  exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (hk c) (divergence_nonnegative (hr c) (hp c))

/-! This is the main simultaneous-category likelihood inequality. A pair of
taxa can use arbitrarily small fractions of the alignment. Every category's
possible improvement is paid for by its saturated regret, so there is no
unjustified inference from one category losing to the total likelihood losing.
-/

theorem covered_marginal_likelihood_bound
    {C B : Type*} [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B]
    {A : C → Type*} [∀ c, Fintype (A c)]
    (I : Finset C) (f : ∀ c, A c → B)
    {k : C → ℝ} {r p q : ∀ c, A c → ℝ} {P Q : B → ℝ} {η : ℝ}
    (hk : ∀ c, 0 ≤ k c) (hr : ∀ c, IsProbability (r c))
    (hp : ∀ c, IsPositiveProbability (p c))
    (hq : ∀ c, IsPositiveProbability (q c))
    (hP : ∀ c ∈ I, pushforward (f c) (p c) = P)
    (hQ : ∀ c ∈ I, pushforward (f c) (q c) = Q)
    (hscore : score k r p - η ≤ score k r q) :
    (∑ c ∈ I, k c) * l1 P Q ^ 2 ≤ 16 * regret k r p + 8 * η := by
  have hd (c : C) (hc : c ∈ I) :
      l1 P Q ^ 2 ≤ 8 * (divergence (r c) (p c) + divergence (r c) (q c)) := by
    have h := l1_pushforward_le (f c) (p c) (q c)
    rw [hP c hc, hQ c hc] at h
    have hn : 0 ≤ l1 P Q := Finset.sum_nonneg fun b _ ↦ abs_nonneg _
    have hs := mul_self_le_mul_self hn h
    nlinarith [two_model_l1_bound (hr c) (hp c) (hq c)]
  have hs := Finset.sum_le_sum (s := I) (fun c hc ↦
    mul_le_mul_of_nonneg_left (hd c hc) (hk c))
  have hsub : (∑ c ∈ I, k c *
      (divergence (r c) (p c) + divergence (r c) (q c))) ≤
      regret k r p + regret k r q := by
    calc
      _ ≤ ∑ c, k c * (divergence (r c) (p c) + divergence (r c) (q c)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun c hc hci ↦ mul_nonneg (hk c) (add_nonneg
            (divergence_nonnegative (hr c) (hp c))
            (divergence_nonnegative (hr c) (hq c))))
      _ = _ := by simp only [regret, mul_add, Finset.sum_add_distrib]
  have hreg : regret k r q ≤ regret k r p + η := by
    have he := divergence_eq_score_difference k r p q
    linarith
  have hrearr : (∑ c ∈ I, k c *
      (8 * (divergence (r c) (p c) + divergence (r c) (q c)))) =
      8 * ∑ c ∈ I, k c * (divergence (r c) (p c) + divergence (r c) (q c)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  rw [hrearr, ← Finset.sum_mul] at hs
  linarith

theorem quartet_perturbation {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      a + c = 3 - δ ∧ b + d = 3 ∧ a + e + d = 3 ∧
      b + e + c = 3 ∧ c + e + d = 2 ∧ a + e + b = 4 := by
  refine ⟨2 - δ / 2, 2, 1 - δ / 2, 1, δ / 2, ?_⟩
  repeat' apply And.intro
  all_goals linarith

theorem quartet_contrast {C : Type*} (i j k l : C) (p q : C → ℝ)
    {t : ℝ} (hp : 4 * t ≤ p i + p j - p k - p l)
    (hq : q i + q j = q k + q l) :
    ∃ c ∈ ({i, j, k, l} : Set C), t ≤ |p c - q c| := by
  by_contra! h
  have hi := (abs_lt.mp (h i (by simp))).2
  have hj := (abs_lt.mp (h j (by simp))).2
  have hk := (abs_lt.mp (h k (by simp))).1
  have hl := (abs_lt.mp (h l (by simp))).1
  linarith

theorem separated_score {C : Type*} [Fintype C] {A : C → Type*} [∀ c, Fintype (A c)]
    (c : C) {k : C → ℝ} {r p q : ∀ c, A c → ℝ} {t η : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hr : ∀ i, IsProbability (r i))
    (hp : ∀ i, IsPositiveProbability (p i)) (hq : ∀ i, IsPositiveProbability (q i))
    (ht : 0 ≤ t) (hsep : t ≤ l1 (p c) (q c))
    (hsmall : 16 * regret k r p + 8 * η < k c * t ^ 2) :
    score k r q < score k r p - η := by
  have bound (u : ∀ i, A i → ℝ) (hu : ∀ i, IsPositiveProbability (u i)) :
      k c * divergence (r c) (u c) ≤ regret k r u := by
    exact Finset.single_le_sum (f := fun i => k i * divergence (r i) (u i))
      (fun i _ => mul_nonneg (hk i) (divergence_nonnegative (hr i) (hu i)))
      (Finset.mem_univ c)
  have hs := mul_le_mul_of_nonneg_left
    (le_trans (pow_le_pow_left₀ ht hsep 2) (two_model_l1_bound (hr c) (hp c) (hq c))) (hk c)
  linarith [bound p hp, bound q hq, divergence_eq_score_difference k r p q]

theorem tilted_event {Ω : Type*} [Fintype Ω] (s : Finset Ω)
    (p q : Ω → ℝ) (hp : ∀ x, 0 < p x) (hq : (1 : ℝ) / 2 ≤ ∑ x ∈ s, q x) :
    1 ≤ 4 * (∑ x ∈ s, p x) * ∑ x, (q x) ^ 2 / p x := by
  let u (x : Ω) := Real.sqrt (p x)
  let v (x : Ω) := q x / u x
  have hu (x : Ω) : u x ^ 2 = p x := Real.sq_sqrt (hp x).le
  have hv (x : Ω) : v x ^ 2 = q x ^ 2 / p x := by unfold v; rw [div_pow, hu]
  have huv (x : Ω) : u x * v x = q x := by
    have hn : 0 < u x := Real.sqrt_pos.mpr (hp x)
    unfold v
    field_simp
  have h := Finset.sum_mul_sq_le_sq_mul_sq s u v
  simp_rw [huv, hu, hv] at h
  have hle : (∑ x ∈ s, q x ^ 2 / p x) ≤ ∑ x, q x ^ 2 / p x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun x _ _ => div_nonneg (sq_nonneg _) (hp x).le)
  have hv' := mul_le_mul_of_nonneg_left hle (show 0 ≤ ∑ x ∈ s, p x from
    Finset.sum_nonneg fun x _ => (hp x).le)
  nlinarith [sq_nonneg ((∑ x ∈ s, q x) - 1 / 2)]

end GTRGaps
