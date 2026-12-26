import GammaTopology.Obstructions

namespace GammaTopology

theorem dist_pos (p : Quintet) (i j : Fin 5) (hij : i ≠ j) : 0 < p.dist i j := by
  have := p.ha; have := p.hb; have := p.hc; have := p.hd
  have := p.he; have := p.hx; have := p.hy
  fin_cases i <;> fin_cases j <;> simp_all [Quintet.dist] <;> positivity

theorem permB_injective : Function.Injective permB := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [permB]

theorem permC_involutive : Function.Involutive permC := by
  intro i; fin_cases i <;> rfl

theorem swapB_involutive : Function.Involutive swapB := by
  intro i; fin_cases i <;> rfl

theorem reverse_dist (p : Quintet) (i j : Fin 5) :
    p.reverse.dist i j = p.dist (revLeaf i) (revLeaf j) := by
  fin_cases i <;> fin_cases j <;> simp [Quintet.dist, Quintet.reverse, revLeaf] <;> ring

theorem rev_permB (i : Fin 5) : revLeaf (permB i) = swapB i := by
  fin_cases i <;> rfl

theorem permB_swapB (i : Fin 5) : permB (swapB i) = revLeaf i := by
  fin_cases i <;> rfl

/-- Addition of one to every off-diagonal distance is a half-unit pendant shift. -/
theorem normalize_dist (p : Quintet) (k g : ℝ) (hk : 0 < k) (hg : 0 < g)
    (i j : Fin 5) (hij : i ≠ j) :
    (p.normalize k g hk hg).dist i j = 1 + p.dist i j / (k*g) := by
  fin_cases i <;> fin_cases j <;> simp_all [Quintet.dist, Quintet.normalize] <;> ring

/-- The correlation coefficient is determined by any positive off-diagonal probability entry. -/
theorem offdiag_injective {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : pairEntry s t 0 u = pairEntry s t 0 v) : u = v := by
  have hst : s*t ≠ 0 := ne_of_gt (mul_pos hs ht)
  apply mul_left_cancel₀ hst
  dsimp [pairEntry] at h
  nlinarith

/-- Equal Gamma correlations imply the coordinatewise power relation. -/
theorem gamma_power {k l t u : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ht : 0 < t) (hu : 0 < u) (h : gammaCorr k t = gammaCorr l u) :
    u = t ^ (k/l) := by
  have hlog : -k * Real.log t = -l * Real.log u :=
    Real.exp_injective (by simpa only [gammaCorr] using h)
  have hl0 : l ≠ 0 := ne_of_gt hl
  have he : Real.log u = Real.log t * (k/l) := by
    apply (mul_right_injective₀ hl0)
    field_simp
    nlinarith
  rw [Real.rpow_def_of_pos ht, ← he, Real.exp_log hu]

theorem gamma_matches_power {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (p q : Quintet) (σ : Fin 5 → Fin 5) (hσ : Function.Injective σ)
    (h : GammaMatches k l p q σ) : Matches (fun t : ℝ => t^(k/l)) p q σ := by
  intro i j hij
  exact (gamma_power hk hl (dist_pos p i j hij)
    (dist_pos q (σ i) (σ j) (fun hEq => hij (hσ hEq))) (h i j hij)).symm

/-- Reversing the ordered model pair preserves the first forbidden topology orbit. -/
theorem gamma_reverseB {k l : ℝ} (p q : Quintet)
    (h : GammaMatches k l p q permB) : GammaMatches l k q.reverse p.reverse permB := by
  intro i j hij
  rw [reverse_dist, reverse_dist, rev_permB, rev_permB]
  have hxy := h (swapB i) (swapB j)
    (fun heq => hij (swapB_involutive.injective heq))
  simpa only [permB_swapB] using hxy.symm

/-- Reversing the ordered model pair preserves the second forbidden topology orbit. -/
theorem gamma_reverseC {k l : ℝ} (p q : Quintet)
    (h : GammaMatches k l p q permC) : GammaMatches l k q p permC := by
  intro i j hij
  have hxy := h (permC i) (permC j)
    (fun heq => hij (permC_involutive.injective heq))
  simpa only [permC_involutive i, permC_involutive j] using hxy.symm

/-- Both forbidden pairs are impossible for every pair of distinct positive Gamma shapes. -/
theorem no_gamma_pair (p q : Quintet) {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hne : k ≠ l) : ¬ GammaMatches k l p q permB ∧ ¬ GammaMatches k l p q permC := by
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · have hr : 1 < l/k := (one_lt_div hk).2 hkl
    constructor
    · intro h
      exact (no_power_pair q.reverse p.reverse hr).1
        (gamma_matches_power hl hk q.reverse p.reverse permB permB_injective
          (gamma_reverseB p q h))
    · intro h
      exact (no_power_pair q p hr).2
        (gamma_matches_power hl hk q p permC permC_involutive.injective
          (gamma_reverseC p q h))
  · have hr : 1 < k/l := (one_lt_div hl).2 hlk
    exact ⟨fun h => (no_power_pair p q hr).1
      (gamma_matches_power hk hl p q permB permB_injective h),
      fun h => (no_power_pair p q hr).2
      (gamma_matches_power hk hl p q permC permC_involutive.injective h)⟩

/-- An obstruction remains an obstruction inside every larger distance system. -/
theorem hereditary_obstruction {X : Type*} (D E : X → X → ℝ) (v : Fin 5 → X)
    (p q : Quintet) (σ : Fin 5 → Fin 5)
    (hD : ∀ i j, i ≠ j → D (v i) (v j) = p.dist i j)
    (hE : ∀ i j, i ≠ j → E (v i) (v j) = q.dist (σ i) (σ j))
    {k l : ℝ} (hn : ¬ GammaMatches k l p q σ) :
    ¬ (∀ a b, gammaCorr k (D a b) = gammaCorr l (E a b)) := by
  intro h
  apply hn
  intro i j hij
  simpa only [hD i j hij, hE i j hij] using h (v i) (v j)

end GammaTopology

namespace GammaTopology

/-- The obstruction concerns the original, unshifted, positive evolutionary branch lengths. -/
theorem no_raw_gamma_pair (p q : Quintet) {k l g : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hg : 0 < g) (hne : k ≠ l) :
    ¬ RawGammaMatches k l g p q permB ∧ ¬ RawGammaMatches k l g p q permC := by
  have hno := no_gamma_pair (p.normalize k g hk hg) (q.normalize l g hl hg) hk hl hne
  constructor
  · intro h
    apply hno.1
    intro i j hij
    rw [normalize_dist p k g hk hg i j hij,
      normalize_dist q l g hl hg (permB i) (permB j) (fun heq => hij (permB_injective heq))]
    exact h i j hij
  · intro h
    apply hno.2
    intro i j hij
    rw [normalize_dist p k g hk hg i j hij,
      normalize_dist q l g hl hg (permC i) (permC j)
        (fun heq => hij (permC_involutive.injective heq))]
    exact h i j hij

/-- No choice of positive branches can make all pairwise site-pattern distributions agree. -/
theorem no_pairwise_pair (p q : Quintet) {k l g s t : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hg : 0 < g) (hs : 0 < s) (ht : 0 < t)
    (hne : k ≠ l) :
    ¬ PairwiseMatches k l g s t p q permB ∧ ¬ PairwiseMatches k l g s t p q permC := by
  have hno := no_raw_gamma_pair p q hk hl hg hne
  constructor
  · intro h
    apply hno.1
    intro i j hij
    exact offdiag_injective hs ht (h i j hij)
  · intro h
    apply hno.2
    intro i j hij
    exact offdiag_injective hs ht (h i j hij)

end GammaTopology

namespace GammaTopology

/-- A complete pairwise distribution recovers its stationary frequencies by row sums. -/
theorem pair_row_sum {S : Type*} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hπ : ∑ t, π t = 1) (corr : ℝ) (s : S) :
    (∑ t, pairEntry (π s) (π t) (if s = t then 1 else 0) corr) = π s := by
  have hp : (∑ t, π s * π t) = π s := by
    rw [← Finset.mul_sum, hπ, mul_one]
  have hd : (∑ t : S, (if s = t then (1 : ℝ) else 0) * π s) = π s := by simp
  unfold pairEntry
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hd, hp]
  ring

/-- Allowing unknown stationary frequencies does not enlarge any full-matrix equality class. -/
theorem stationary_frequencies_identified {S : Type*} [Fintype S] [DecidableEq S]
    (π ρ : S → ℝ) (hπ : ∑ t, π t = 1) (hρ : ∑ t, ρ t = 1) (c d : ℝ)
    (h : ∀ s t, pairEntry (π s) (π t) (if s = t then 1 else 0) c =
      pairEntry (ρ s) (ρ t) (if s = t then 1 else 0) d) : π = ρ := by
  funext s
  calc
    π s = ∑ t, pairEntry (π s) (π t) (if s = t then 1 else 0) c :=
      (pair_row_sum π hπ c s).symm
    _ = ∑ t, pairEntry (ρ s) (ρ t) (if s = t then 1 else 0) d := by
      apply Finset.sum_congr rfl
      intro t ht
      exact h s t
    _ = ρ s := pair_row_sum ρ hρ d s

end GammaTopology
