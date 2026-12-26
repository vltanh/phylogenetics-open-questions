module

public import ClusterCuts.Internal
public import ClusterCuts.Between
public import ClusterCuts.Degree

@[expose] public noncomputable section

namespace ClusterCuts

open Filter Finset Real
open scoped Classical Topology

variable {V : ℕ → Type} [∀ m, DecidableEq (V m)]

structure Region (E : Experiment (fun m => V m × V m)) (a : ℝ)
    (S : ∀ m, Finset (V m)) : Prop where
  size : ∀ m, (S m).card = m
  orient : ∀ m, ∀ x ∈ S m, ∀ y ∈ S m, x ≠ y → ((x,y) ∈ E.pool m ↔ (y,x) ∉ E.pool m)
  constant : ∀ m, ∀ e ∈ E.pool m, e.1 ∈ S m → e.2 ∈ S m → E.prob m e = a * log m / m

variable {E : Experiment (fun m => V m × V m)} {a : ℝ} {S : ∀ m, Finset (V m)}

lemma Region.many (R : Region E a S) (ha : 0 < a)
    (t : ℕ → ℝ) (c K : ℝ) (hc : 0 < c) (hk : c < K) (hK : degreeRate c K = 1)
    (large : K ≤ a)
    (ratio : Tendsto (fun m => t m / log m) atTop (𝓝 c)) :
    Tendsto (fun m => ∑ A ∈ (S m).powerset.filter (fun A => 2 ≤ A.card ∧ A.card ≤ m/2),
      binTail (A.card * (m - A.card)) (a * log m / m) (t m)) atTop (𝓝 0) := by
  have multi := multiple_cuts_limit V S R.size (fun m A => A.card * (m - A.card))
    a c K (1/2) ha hc hk (by norm_num) hK t ratio
  have sm : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ A ⊆ S m,
      (A.card : ℝ) ≤ δ*m → (A.card : ℝ) * ((K/a-2*δ)*m) ≤ (A.card * (m - A.card) : ℕ) := by
    intro δ hd
    filter_upwards with m A h le
    have sub := (card_le_card h).trans (R.size m).le
    rw [Nat.cast_mul, Nat.cast_sub sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have b := mul_le_mul_of_nonneg_right ((div_le_one ha).mpr large) (Nat.cast_nonneg (α := ℝ) m)
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  have lg : ∀ᶠ m : ℕ in atTop, ∀ A ⊆ S m, A.card ≤ m/2 →
      1/2 * (A.card : ℝ) * m ≤ (A.card * (m - A.card) : ℕ) := by
    filter_upwards with m A _ h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    have u : (A.card:ℝ) * 2 ≤ m := by exact_mod_cast (show A.card * 2 ≤ m by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  exact multi sm lg

lemma Region.high (R : Region E a S) (ha : 0 < a)
    (t : ℕ → ℝ) (c K : ℝ) (hc : 0 < c) (hk : c < K) (hK : degreeRate c K = 1)
    (large : K ≤ a)
    (ratio : Tendsto (fun m => t m / log m) atTop (𝓝 c))
    (tail : Tendsto (fun m : ℕ => (m:ℝ) * binTail (m-1) (a * log m / m) (t m))
      atTop (𝓝 0)) :
    E.whp (fun m G => Robust (weightGraph G) (t m) (S m)) := by
  have endpt := tail.add (R.many ha t c K hc hk hK large ratio)
  rw [add_zero] at endpt
  apply squeeze_zero' _ _ endpt
  · filter_upwards [E.valid] with m hm using chance_nonneg _ _ hm _
  · filter_upwards [E.valid] with m hm
    exact internal_failure_le _ _ (R.size m) _ _ _ _ hm (R.orient m) (R.constant m)

lemma Region.low (R : Region E a S) (ha : 0 < a) (t : ℕ → ℝ)
    (tail : Tendsto (fun m : ℕ => (m:ℝ) * binTail (m-1) (a * log m / m) (t m))
      atTop atTop) :
    Tendsto (fun m => chance (E.pool m) (E.prob m)
      (fun G => Robust (weightGraph G) (t m) (S m))) atTop (𝓝 0) := by
  have p := small_probability a
  have lim := (tendsto_const_nhds.div_atTop tail (a := (1 : ℝ))).add
    (p.div (tendsto_const_nhds.sub p) (by norm_num : (1:ℝ)-0 ≠ 0))
  rw [zero_div,add_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [E.valid] with m hm using chance_nonneg _ _ hm _
  · filter_upwards [E.valid, eventually_ge_atTop 2, within_valid _ ha.le,
      p.eventually (gt_mem_nhds zero_lt_one), tail.eventually (eventually_gt_atTop 0)]
        with m hv hm hq hu he
    exact internal_success_le _ _ (R.size m) _ _ _ _ hv (R.orient m) (R.constant m)
      hm hq.1 hu he

lemma size_m_one :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, |((m-1 : ℕ):ℝ) - (m:ℝ)| ≤ C := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Nat.cast_sub hm,Nat.cast_one]
  simp

lemma Region.strong (R : Region E a S) (ha : 0 < a)
    (t : ℕ → ℝ) (c K : ℝ) (hc : 0 < c) (hk : c < K) (hK : degreeRate c K = 1)
    (large : K ≤ a) (bound : ∃ C, ∀ᶠ m in atTop, |t m - c * log m| ≤ C) :
    E.whp (fun m G => Robust (weightGraph G) (t m) (S m)) := by
  apply R.high ha t c K hc hk hK large (log_ratio _ _ bound)
  have h := degree_upper (fun m => m-1) t a 1 c K ha one_pos hc hk hK
    (by simpa only [one_mul] using size_m_one) bound (by simpa only [mul_one] using large)
  exact h

lemma Region.weak (R : Region E a S) (ha : 0 < a)
    (t : ℕ → ℝ) (c K : ℝ) (hc : 0 < c) (hk : c < K) (hK : degreeRate c K = 1)
    (small : a < K) (bound : ∃ C, ∀ᶠ m in atTop, |t m - c * log m| ≤ C) :
    Tendsto (fun m => chance (E.pool m) (E.prob m)
      (fun G => Robust (weightGraph G) (t m) (S m))) atTop (𝓝 0) := by
  exact R.low ha t (degree_lower (fun m => m-1) t a 1 c K ha one_pos hc hk hK
    (by simpa only [one_mul] using size_m_one) bound (by simpa only [mul_one] using small))

end ClusterCuts
