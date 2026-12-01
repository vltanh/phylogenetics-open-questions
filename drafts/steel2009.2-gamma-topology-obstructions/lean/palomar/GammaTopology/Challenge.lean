-- Canonical definitions copied verbatim from GammaTopology/Defs.lean.
-- BEGIN SHARED DEFINITIONS
import Mathlib

set_option autoImplicit false
namespace GammaTopology

/-- Positive edge lengths of the five-leaf tree with cherries `01`, `34`, and middle leaf `2`. -/
structure Quintet where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  x : ℝ
  y : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  hx : 0 < x
  hy : 0 < y

/-- The sum of the edge lengths on the unique path between the indicated leaves. -/
def Quintet.dist (p : Quintet) (i j : Fin 5) : ℝ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => p.a + p.b
  | 0, 2 | 2, 0 => p.a + p.x + p.c
  | 0, 3 | 3, 0 => p.a + p.x + p.y + p.d
  | 0, 4 | 4, 0 => p.a + p.x + p.y + p.e
  | 1, 2 | 2, 1 => p.b + p.x + p.c
  | 1, 3 | 3, 1 => p.b + p.x + p.y + p.d
  | 1, 4 | 4, 1 => p.b + p.x + p.y + p.e
  | 2, 3 | 3, 2 => p.c + p.y + p.d
  | 2, 4 | 4, 2 => p.c + p.y + p.e
  | 3, 4 | 4, 3 => p.d + p.e
  | _, _ => 0

/-- Relabel the base tree to cherries `02`, `14` and middle leaf `3`. -/
def permB (i : Fin 5) : Fin 5 :=
  match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4

/-- Relabel the base tree to cherries `03`, `14` and middle leaf `2`. -/
def permC (i : Fin 5) : Fin 5 :=
  match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 4

/-- Equality after a coordinatewise transform, only on distinct leaves. -/
def Matches (f : ℝ → ℝ) (p q : Quintet) (σ : Fin 5 → Fin 5) : Prop :=
  ∀ i j : Fin 5, i ≠ j → f (p.dist i j) = q.dist (σ i) (σ j)

/-- Correlation factor in an equal-input Gamma model in normalized distance coordinates. -/
noncomputable def gammaCorr (k t : ℝ) : ℝ := Real.exp (-k * Real.log t)

/-- Equal pairwise correlations for two normalized positive quintet metrics. -/
def GammaMatches (k l : ℝ) (p q : Quintet) (σ : Fin 5 → Fin 5) : Prop :=
  ∀ i j : Fin 5, i ≠ j → gammaCorr k (p.dist i j) = gammaCorr l (q.dist (σ i) (σ j))

/-- Equal-input pairwise probability entry. The Kronecker term is 1 for equal states. -/
def pairEntry (πs πt delta corr : ℝ) : ℝ :=
  πs * πt + (delta * πs - πs * πt) * corr

end GammaTopology

namespace GammaTopology

def revLeaf (i : Fin 5) : Fin 5 :=
  match i.val with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 0

def swapB (i : Fin 5) : Fin 5 :=
  match i.val with | 0 => 4 | 1 => 1 | 2 => 3 | 3 => 2 | _ => 0

def Quintet.reverse (p : Quintet) : Quintet :=
  ⟨p.e, p.d, p.c, p.b, p.a, p.y, p.x, p.he, p.hd, p.hc, p.hb, p.ha, p.hy, p.hx⟩

noncomputable def Quintet.normalize (p : Quintet) (k g : ℝ) (hk : 0 < k) (hg : 0 < g) : Quintet :=
  ⟨1/2 + p.a/(k*g), 1/2 + p.b/(k*g), 1/2 + p.c/(k*g),
    1/2 + p.d/(k*g), 1/2 + p.e/(k*g), p.x/(k*g), p.y/(k*g),
    add_pos (by norm_num) (div_pos p.ha (mul_pos hk hg)),
    add_pos (by norm_num) (div_pos p.hb (mul_pos hk hg)),
    add_pos (by norm_num) (div_pos p.hc (mul_pos hk hg)),
    add_pos (by norm_num) (div_pos p.hd (mul_pos hk hg)),
    add_pos (by norm_num) (div_pos p.he (mul_pos hk hg)),
    div_pos p.hx (mul_pos hk hg), div_pos p.hy (mul_pos hk hg)⟩

end GammaTopology

namespace GammaTopology

/-- Correlation equality in ordinary evolutionary-distance coordinates. -/
def RawGammaMatches (k l g : ℝ) (p q : Quintet) (σ : Fin 5 → Fin 5) : Prop :=
  ∀ i j : Fin 5, i ≠ j →
    gammaCorr k (1 + p.dist i j / (k*g)) =
    gammaCorr l (1 + q.dist (σ i) (σ j) / (l*g))

/-- Equality of one off-diagonal site-pattern probability for every leaf pair. -/
def PairwiseMatches (k l g s t : ℝ) (p q : Quintet) (σ : Fin 5 → Fin 5) : Prop :=
  ∀ i j : Fin 5, i ≠ j →
    pairEntry s t 0 (gammaCorr k (1 + p.dist i j / (k*g))) =
    pairEntry s t 0 (gammaCorr l (1 + q.dist (σ i) (σ j) / (l*g)))

end GammaTopology
-- END SHARED DEFINITIONS

namespace GammaTopologyChallenge
open GammaTopology

theorem rectangle_lt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a < b) (hcd : c < d) :
    f (a + d) + f (b + c) < f (a + c) + f (b + d) := by
  sorry

theorem rectangle_eq_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    f (a + c) + f (b + d) = f (a + d) + f (b + c) ↔ a = b ∨ c = d := by
  sorry

theorem rectangle_reverse_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    f (a + c) + f (b + d) < f (a + d) + f (b + c) ↔
      (a < b ∧ d < c) ∨ (b < a ∧ c < d) := by
  sorry

theorem weak_majorization {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) {u v w z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (hs : u + v < w + z) (huz : u < z) (hvz : v < z) :
    f u + f v < f w + f z := by
  sorry

theorem no_typeB {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) (p q : Quintet) : ¬ Matches f p q permB := by
  sorry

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
  sorry

theorem no_typeC {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) (p q : Quintet) : ¬ Matches f p q permC := by
  sorry

theorem no_power_pair (p q : Quintet) {r : ℝ} (hr : 1 < r) :
    ¬ Matches (fun t : ℝ => t ^ r) p q permB ∧
    ¬ Matches (fun t : ℝ => t ^ r) p q permC := by
  sorry

theorem normalize_dist (p : Quintet) (k g : ℝ) (hk : 0 < k) (hg : 0 < g)
    (i j : Fin 5) (hij : i ≠ j) :
    (p.normalize k g hk hg).dist i j = 1 + p.dist i j / (k*g) := by
  sorry

theorem offdiag_injective {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : pairEntry s t 0 u = pairEntry s t 0 v) : u = v := by
  sorry

theorem gamma_power {k l t u : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ht : 0 < t) (hu : 0 < u) (h : gammaCorr k t = gammaCorr l u) :
    u = t ^ (k/l) := by
  sorry

theorem no_gamma_pair (p q : Quintet) {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hne : k ≠ l) : ¬ GammaMatches k l p q permB ∧ ¬ GammaMatches k l p q permC := by
  sorry

theorem no_raw_gamma_pair (p q : Quintet) {k l g : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hg : 0 < g) (hne : k ≠ l) :
    ¬ RawGammaMatches k l g p q permB ∧ ¬ RawGammaMatches k l g p q permC := by
  sorry

theorem no_pairwise_pair (p q : Quintet) {k l g s t : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hg : 0 < g) (hs : 0 < s) (ht : 0 < t)
    (hne : k ≠ l) :
    ¬ PairwiseMatches k l g s t p q permB ∧ ¬ PairwiseMatches k l g s t p q permC := by
  sorry

theorem hereditary_obstruction {X : Type*} (D E : X → X → ℝ) (v : Fin 5 → X)
    (p q : Quintet) (σ : Fin 5 → Fin 5)
    (hD : ∀ i j, i ≠ j → D (v i) (v j) = p.dist i j)
    (hE : ∀ i j, i ≠ j → E (v i) (v j) = q.dist (σ i) (σ j))
    {k l : ℝ} (hn : ¬ GammaMatches k l p q σ) :
    ¬ (∀ a b, gammaCorr k (D a b) = gammaCorr l (E a b)) := by
  sorry

theorem pair_row_sum {S : Type*} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hπ : ∑ t, π t = 1) (corr : ℝ) (s : S) :
    (∑ t, pairEntry (π s) (π t) (if s = t then 1 else 0) corr) = π s := by
  sorry

theorem stationary_frequencies_identified {S : Type*} [Fintype S] [DecidableEq S]
    (π ρ : S → ℝ) (hπ : ∑ t, π t = 1) (hρ : ∑ t, ρ t = 1) (c d : ℝ)
    (h : ∀ s t, pairEntry (π s) (π t) (if s = t then 1 else 0) c =
      pairEntry (ρ s) (ρ t) (if s = t then 1 else 0) d) : π = ρ := by
  sorry

end GammaTopologyChallenge
