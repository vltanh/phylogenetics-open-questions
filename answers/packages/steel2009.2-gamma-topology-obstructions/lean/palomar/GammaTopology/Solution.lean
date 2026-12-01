import GammaTopology.Main

set_option autoImplicit false
namespace GammaTopologyChallenge
open GammaTopology

theorem rectangle_lt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a < b) (hcd : c < d) :
    f (a + d) + f (b + c) < f (a + c) + f (b + d) := by
  exact GammaTopology.rectangle_lt hf ha hb hc hd hab hcd

theorem rectangle_eq_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    f (a + c) + f (b + d) = f (a + d) + f (b + c) ↔ a = b ∨ c = d := by
  exact GammaTopology.rectangle_eq_iff hf ha hb hc hd

theorem rectangle_reverse_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    f (a + c) + f (b + d) < f (a + d) + f (b + c) ↔
      (a < b ∧ d < c) ∨ (b < a ∧ c < d) := by
  exact GammaTopology.rectangle_reverse_iff hf ha hb hc hd

theorem weak_majorization {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) {u v w z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (hs : u + v < w + z) (huz : u < z) (hvz : v < z) :
    f u + f v < f w + f z := by
  exact GammaTopology.weak_majorization hf hm hu hv hw hz hs huz hvz

theorem no_typeB {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) (p q : Quintet) : ¬ Matches f p q permB := by
  exact GammaTopology.no_typeB hf hm p q

theorem oriented_obstruction {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0))
    {a b c d e x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y)
    (hab : a < b) (hed : e < d)
    (h₂ : f (a + x + c) + f (b + x + y + e) <
      f (a + x + y + e) + f (b + x + c))
    (h₃ : f (b + x + y + e) + f (c + y + d) <
      f (b + x + y + d) + f (c + y + e))
    (h₄ : f (a + x + y + d) + f (c + y + e) <
      f (a + x + y + e) + f (c + y + d))
    (heq : f (a + b) + f (c + y + e) =
      f (a + x + y + e) + f (b + x + c)) : False := by
  exact GammaTopology.oriented_obstruction hf hm ha hb hc hd he hx hy hab hed h₂ h₃ h₄ heq

theorem no_typeC {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) (p q : Quintet) : ¬ Matches f p q permC := by
  exact GammaTopology.no_typeC hf hm p q

theorem no_power_pair (p q : Quintet) {r : ℝ} (hr : 1 < r) :
    ¬ Matches (fun t : ℝ => t ^ r) p q permB ∧
    ¬ Matches (fun t : ℝ => t ^ r) p q permC := by
  exact GammaTopology.no_power_pair p q hr

theorem normalize_dist (p : Quintet) (k g : ℝ) (hk : 0 < k) (hg : 0 < g)
    (i j : Fin 5) (hij : i ≠ j) :
    (p.normalize k g hk hg).dist i j = 1 + p.dist i j / (k*g) := by
  exact GammaTopology.normalize_dist p k g hk hg i j hij

theorem offdiag_injective {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : pairEntry s t 0 u = pairEntry s t 0 v) : u = v := by
  exact GammaTopology.offdiag_injective hs ht h

theorem gamma_power {k l t u : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ht : 0 < t) (hu : 0 < u) (h : gammaCorr k t = gammaCorr l u) :
    u = t ^ (k/l) := by
  exact GammaTopology.gamma_power hk hl ht hu h

theorem no_gamma_pair (p q : Quintet) {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hne : k ≠ l) : ¬ GammaMatches k l p q permB ∧ ¬ GammaMatches k l p q permC := by
  exact GammaTopology.no_gamma_pair p q hk hl hne

theorem no_raw_gamma_pair (p q : Quintet) {k l g : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hg : 0 < g) (hne : k ≠ l) :
    ¬ RawGammaMatches k l g p q permB ∧ ¬ RawGammaMatches k l g p q permC := by
  exact GammaTopology.no_raw_gamma_pair p q hk hl hg hne

theorem no_pairwise_pair (p q : Quintet) {k l g s t : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hg : 0 < g) (hs : 0 < s) (ht : 0 < t)
    (hne : k ≠ l) :
    ¬ PairwiseMatches k l g s t p q permB ∧ ¬ PairwiseMatches k l g s t p q permC := by
  exact GammaTopology.no_pairwise_pair p q hk hl hg hs ht hne

theorem hereditary_obstruction {X : Type*} (D E : X → X → ℝ) (v : Fin 5 → X)
    (p q : Quintet) (σ : Fin 5 → Fin 5)
    (hD : ∀ i j, i ≠ j → D (v i) (v j) = p.dist i j)
    (hE : ∀ i j, i ≠ j → E (v i) (v j) = q.dist (σ i) (σ j))
    {k l : ℝ} (hn : ¬ GammaMatches k l p q σ) :
    ¬ (∀ a b, gammaCorr k (D a b) = gammaCorr l (E a b)) := by
  exact GammaTopology.hereditary_obstruction D E v p q σ hD hE hn

theorem pair_row_sum {S : Type*} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hπ : ∑ t, π t = 1) (corr : ℝ) (s : S) :
    (∑ t, pairEntry (π s) (π t) (if s = t then 1 else 0) corr) = π s := by
  exact GammaTopology.pair_row_sum π hπ corr s

theorem stationary_frequencies_identified {S : Type*} [Fintype S] [DecidableEq S]
    (π ρ : S → ℝ) (hπ : ∑ t, π t = 1) (hρ : ∑ t, ρ t = 1) (c d : ℝ)
    (h : ∀ s t, pairEntry (π s) (π t) (if s = t then 1 else 0) c =
      pairEntry (ρ s) (ρ t) (if s = t then 1 else 0) d) : π = ρ := by
  exact GammaTopology.stationary_frequencies_identified π ρ hπ hρ c d h

end GammaTopologyChallenge
