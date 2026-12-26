module
public import RandomCFN.Defs
public section

namespace RandomCFNChallenge
open RandomCFN Finset
open scoped Classical
theorem lower (t p q v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p*q = v^2) :
    env t v ≤ pair t p q := by
  sorry

theorem projected (x y z D a b c d e : ℝ)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    ∃ v w, 0 ≤ v ∧ 0 ≤ w ∧ w ≤ v ∧
      relax x y z D v w ≤ full x y z D a b c d e := by
  sorry

theorem swap (x y v w : ℝ) (xy : y ≤ x) (vw : w ≤ v) :
    env x v + env y w ≤ env y v + env x w ∧
    (y < x → w < v → y < 2*v → env x v + env y w < env y v + env x w) := by
  sorry

theorem sideMin (y z w : ℝ) (hy : z ≤ y) (hz : 0 < z) (hw : 0 ≤ w) :
    (y-z)^2 ≤ env y w + env z w ∧
    (env y w + env z w ≤ (y-z)^2 → w = (y+z)/2) := by
  sorry

theorem within (x D r v : ℝ) (pos : 0 < r) (up : r < 1) (hv : 0 ≤ v)
    (d : 0 ≤ D) (cap : D ≤ r^2) (h : x = r*(1+r^2-D)) (ne : v ≠ r) :
    2*(r-x)^2 + (r^2-D)^2 < env x v + (v^2-D)^2 := by
  sorry

theorem minimum (x y z D r v w : ℝ) (s : Phase x y z D r)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (low : relax x y z D v w ≤ minLoss x y z D r) :
    v = r ∧ w = (y+z)/2 ∧ relax x y z D v w = minLoss x y z D r := by
  sorry

theorem root (x y z A : ℝ) (hz : 0 < z) (yz : z ≤ y)
    (ya : y ≤ A) (za : z < A) (ax : A ≤ x) (up : x < 1) :
    ∃ r, Phase x y z (A^2) r ∧ r ≤ x := by
  sorry

theorem attain (x y z D r : ℝ) (s : Phase x y z D r) :
    ∃ a e, unit a ∧ unit e ∧ full x y z D a a a a e = minLoss x y z D r := by
  sorry

theorem best (x y z D r a b c d e : ℝ) (s : Phase x y z D r)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r ≤ full x y z D a b c d e := by
  sorry

theorem wrong (x y z D r a b c d e : ℝ) (s : Phase x y z D r) (h : y < x)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r < full y x z D a b c d e := by
  sorry

theorem third (x y z D r a b c d e : ℝ) (s : Phase x y z D r) (h : z < x)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r < full z x y D a b c d e := by
  sorry

theorem threshold (m z u : ℝ) (hm : 0 < m) :
    m * (m*z) < u * (m^2 + (m*z)^2)/2 ↔ 2*z / (1+z^2) < u := by
  sorry

theorem frequency (a : ℝ) :
    (∫ z in a..1, radial z) = 1-a-Real.log (2/(1+a^2)) := by
  sorry

theorem zero : (∫ z in (0:ℝ)..1, radial z) = 1-Real.log 2 := by
  sorry

theorem eliminate (p q : Fin 3 → ℝ) (w : ℝ)
    (hp : evalQ p w = 0) (hq : evalQ q w = 0) : eliminant p q = 0 := by
  sorry

theorem nonzero : eliminant ![1,2,1] ![-1,-3,0] = 4 := by
  sorry

theorem invariant (u v s t m L δ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (gap : u*v ≤ s*t)
    (first : m-δ ≤ u) (second : m-δ ≤ v) (third : s ≤ L+δ) (last : t ≤ L+δ) :
    (m-L)/2 ≤ δ := by
  sorry

theorem interval (w p q : ℝ) (a : 46/100 ≤ w) (b : w ≤ 54/100)
    (c : 22/100 ≤ p) (d : p ≤ 33/100) (e : 0 ≤ q) (f : q ≤ (15/1000)^2) :
    1/10 ≤ w*p + (1-w)*q ∧ w*p + (1-w)*q ≤ 18/100 := by
  sorry

theorem certificate (m M L E : ℝ) (hm : 1/10 ≤ m) (h : m ≤ M)
    (hi : M ≤ 18/100) (l : L = 15/1000) (loss : E ≤ L^2+(m*M)^2) :
    E < (1-M)^2*((m-L)/2)^2 ∧
    E < ((1-M)^2-2*L)*((m-L)^2/8) := by
  sorry

theorem mass (p : ℝ) (h : 8/100 ≤ p) :
    (1:ℝ)/10^10 < 4 * (8/100) * (15/1000)^4 * p^2 := by
  sorry

open Filter Topology
variable {X : Type*}

theorem bracket (R W : Set X) (score lo hi : X → ℝ)
    (l : ∀ x, lo x ≤ score x) (h : ∀ x, score x ≤ hi x) :
    ((∃ w ∈ W, ∀ r ∈ R, hi r < lo w) → (∃ w ∈ W, ∀ r ∈ R, score r < score w)) ∧
    ((∃ w ∈ W, ∀ r ∈ R, score r < score w) →
     (∃ w ∈ W, ∀ r ∈ R, w ≠ r ∧ lo r < hi w)) := by
  sorry

theorem winning (R W : Set X) (finite : R.Finite) (score : X → ℝ) (lo hi : ℕ → X → ℝ)
    (l : ∀ x, Tendsto (fun i => lo i x) atTop (𝓝 (score x)))
    (h : ∀ x, Tendsto (fun i => hi i x) atTop (𝓝 (score x)))
    (win : ∃ w ∈ W, ∀ r ∈ R, score r < score w) :
    ∀ᶠ i in atTop, ∃ w ∈ W, ∀ r ∈ R, hi i r < lo i w := by
  sorry

theorem losing (R W : Set X) (finite : W.Finite) (score : X → ℝ) (lo hi : ℕ → X → ℝ)
    (l : ∀ x, Tendsto (fun i => lo i x) atTop (𝓝 (score x)))
    (h : ∀ x, Tendsto (fun i => hi i x) atTop (𝓝 (score x)))
    (r : X) (a : r ∈ R) (strict : ∀ w ∈ W, w ≠ r → score w < score r) :
    ∀ᶠ i in atTop, ¬ ∃ w ∈ W, ∀ y ∈ R, w ≠ y ∧ lo i y < hi i w := by
  sorry

end RandomCFNChallenge
