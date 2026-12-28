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
