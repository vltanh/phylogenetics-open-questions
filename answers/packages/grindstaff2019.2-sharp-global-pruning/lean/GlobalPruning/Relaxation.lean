import GlobalPruning.Sharp

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

 theorem relaxed_zero_iff (L : Finset α) (target x : Weight α) :
    Relaxed L target 0 x ↔ IsTree x ∧ prune L x = target := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    ext t
    have ht := abs_le.mp (h t)
    linarith
  · rintro ⟨hx, h⟩
    exact ⟨hx, by intro t; simp [h]⟩

 theorem relaxed_monotone (L : Finset α) (target x : Weight α) {ε δ : ℝ}
    (h : ε ≤ δ) : Relaxed L target ε x → Relaxed L target δ x := by
  rintro ⟨hx, hr⟩
  exact ⟨hx, fun t => (hr t).trans h⟩

/-- Target perturbations move the relaxation threshold by at most their size,
regardless of whether the target changes orthant. -/
 theorem relaxed_target_stability (L : Finset α) {target target' x : Weight α}
    {ε δ : ℝ} (h : Relaxed L target ε x) (hδ : CoordinateClose target target' δ) :
    Relaxed L target' (ε + δ) x := by
  refine ⟨h.1, ?_⟩
  intro t
  exact (abs_sub_le (prune L x t) (target t) (target' t)).trans
    (add_le_add (h.2 t) (hδ t))

/-- Every radius is allowed: no minimum-edge or supporting-orthant hypothesis. -/
 theorem neighborhood_in_relaxation (L : Finset α) {target x y : Weight α}
    {r : ℝ} (hx : IsTree x) (hy : IsTree y) (hyt : prune L y = target)
    (hxy : bhv x y ≤ r) :
    Relaxed L target (Real.sqrt (missing L + 1) * r) x := by
  refine ⟨hx, ?_⟩
  intro t
  have hco := coordinate_le_bhv (prune_isTree L hx) (prune_isTree L hy) t
  rw [hyt] at hco
  have hpr := global_pruning_lipschitz L hx hy
  rw [hyt] at hpr
  exact hco.trans (hpr.trans
    (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _)))

/-- A violated coordinate gives a certified lower bound, useful for rejecting
candidate extensions when an incumbent distance is already available. -/
 theorem residual_certificate (L : Finset α) {target x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hyt : prune L y = target)
    (t : Finset α) :
    |prune L x t - target t| / Real.sqrt (missing L + 1) ≤ bhv x y := by
  have hc : 0 < Real.sqrt (missing L + 1 : ℝ) := by positivity
  apply (div_le_iff₀ hc).mpr
  have h := (neighborhood_in_relaxation L hx hy hyt (le_refl (bhv x y))).2 t
  simpa only [mul_comm] using h

/-- The global relaxation is exactly a finite disjunction of linear systems.
Orthants are not required to display the target topology. -/
 theorem relaxed_iff_finite_lp (L : Finset α) (target x : Weight α) (ε : ℝ) :
    Relaxed L target ε x ↔
      ∃ S : Finset (Finset α), Laminar S ∧ ∅ ∉ S ∧ RowsFeasible L target ε S x := by
  constructor
  · rintro ⟨hx, hε⟩
    refine ⟨active x, hx.2.2, ?_, hx.1, ?_, ?_⟩
    · simpa only [mem_active, not_not] using hx.2.1
    · intro s hs
      simpa only [mem_active, not_not] using hs
    · intro t
      have hz : ∀ s, s ∉ active x → x s = 0 := by
        intro s hs
        simpa only [mem_active, not_not] using hs
      rw [← prune_on_support L x (active x) hz t]
      exact abs_le.mp (hε t)
  · rintro ⟨S, hS, he, hn, hz, hr⟩
    have hx : IsTree x := by
      refine ⟨hn, hz ∅ he, laminar_subset hS ?_⟩
      intro s hs
      by_contra hsS
      exact (mem_active x s).mp hs (hz s hsS)
    refine ⟨hx, ?_⟩
    intro t
    rw [prune_on_support L x S hz t]
    exact abs_le.mpr (hr t)

/-- For any finite number of incomplete trees, use the same orthant in every
linear system and concatenate their rows. -/
 theorem simultaneous_relaxation_iff_lp {ι : Type*} [Fintype ι]
    (L : ι → Finset α) (target : ι → Weight α) (x : Weight α) (ε : ℝ) :
    (IsTree x ∧ ∀ i t, |prune (L i) x t - target i t| ≤ ε) ↔
      ∃ S : Finset (Finset α), Laminar S ∧ ∅ ∉ S ∧
        (∀ s, 0 ≤ x s) ∧ (∀ s, s ∉ S → x s = 0) ∧
        ∀ i t, let r :=
          (if t.Nonempty then ∑ s ∈ fiber S (L i) t, x s else 0) - target i t;
          -ε ≤ r ∧ r ≤ ε := by
  constructor
  · rintro ⟨hx, hε⟩
    have hz : ∀ s, s ∉ active x → x s = 0 := by
      intro s hs
      simpa only [mem_active, not_not] using hs
    refine ⟨active x, hx.2.2, ?_, hx.1, hz, ?_⟩
    · simpa only [mem_active, not_not] using hx.2.1
    · intro i t
      rw [← prune_on_support (L i) x (active x) hz t]
      exact abs_le.mp (hε i t)
  · rintro ⟨S, hS, he, hn, hz, hr⟩
    have hx : IsTree x := by
      refine ⟨hn, hz ∅ he, laminar_subset hS ?_⟩
      intro s hs
      by_contra hsS
      exact (mem_active x s).mp hs (hz s hsS)
    refine ⟨hx, ?_⟩
    intro i t
    rw [prune_on_support (L i) x S hz t]
    exact abs_le.mpr (hr i t)

end GlobalPruning
