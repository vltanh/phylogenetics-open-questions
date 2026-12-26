module
public import RandomCFN.Brackets
public section

namespace RandomCFNChallenge
open RandomCFN Finset
open scoped Classical
theorem lower (t p q v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p*q = v^2) :
    env t v ≤ pair t p q :=
  RandomCFN.lower t p q v hp hq h

theorem projected (x y z D a b c d e : ℝ)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    ∃ v w, 0 ≤ v ∧ 0 ≤ w ∧ w ≤ v ∧
      relax x y z D v w ≤ full x y z D a b c d e :=
  RandomCFN.projected x y z D a b c d e ha hb hc hd he

theorem swap (x y v w : ℝ) (xy : y ≤ x) (vw : w ≤ v) :
    env x v + env y w ≤ env y v + env x w ∧
    (y < x → w < v → y < 2*v → env x v + env y w < env y v + env x w) :=
  RandomCFN.swap x y v w xy vw

theorem sideMin (y z w : ℝ) (hy : z ≤ y) (hz : 0 < z) (hw : 0 ≤ w) :
    (y-z)^2 ≤ env y w + env z w ∧
    (env y w + env z w ≤ (y-z)^2 → w = (y+z)/2) :=
  RandomCFN.sideMin y z w hy hz hw

theorem within (x D r v : ℝ) (pos : 0 < r) (up : r < 1) (hv : 0 ≤ v)
    (d : 0 ≤ D) (cap : D ≤ r^2) (h : x = r*(1+r^2-D)) (ne : v ≠ r) :
    2*(r-x)^2 + (r^2-D)^2 < env x v + (v^2-D)^2 :=
  RandomCFN.within x D r v pos up hv d cap h ne

theorem minimum (x y z D r v w : ℝ) (s : Phase x y z D r)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (low : relax x y z D v w ≤ minLoss x y z D r) :
    v = r ∧ w = (y+z)/2 ∧ relax x y z D v w = minLoss x y z D r :=
  RandomCFN.minimum x y z D r v w s hv hw low

theorem root (x y z A : ℝ) (hz : 0 < z) (yz : z ≤ y)
    (ya : y ≤ A) (za : z < A) (ax : A ≤ x) (up : x < 1) :
    ∃ r, Phase x y z (A^2) r ∧ r ≤ x :=
  RandomCFN.root x y z A hz yz ya za ax up

theorem attain (x y z D r : ℝ) (s : Phase x y z D r) :
    ∃ a e, unit a ∧ unit e ∧ full x y z D a a a a e = minLoss x y z D r :=
  RandomCFN.attain x y z D r s

theorem best (x y z D r a b c d e : ℝ) (s : Phase x y z D r)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r ≤ full x y z D a b c d e :=
  RandomCFN.best x y z D r a b c d e s ha hb hc hd he

theorem wrong (x y z D r a b c d e : ℝ) (s : Phase x y z D r) (h : y < x)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r < full y x z D a b c d e :=
  RandomCFN.wrong x y z D r a b c d e s h ha hb hc hd he

theorem third (x y z D r a b c d e : ℝ) (s : Phase x y z D r) (h : z < x)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r < full z x y D a b c d e :=
  RandomCFN.third x y z D r a b c d e s h ha hb hc hd he

theorem threshold (m z u : ℝ) (hm : 0 < m) :
    m * (m*z) < u * (m^2 + (m*z)^2)/2 ↔ 2*z / (1+z^2) < u :=
  RandomCFN.threshold m z u hm

theorem frequency (a : ℝ) :
    (∫ z in a..1, radial z) = 1-a-Real.log (2/(1+a^2)) :=
  RandomCFN.frequency a

theorem zero : (∫ z in (0:ℝ)..1, radial z) = 1-Real.log 2 :=
  RandomCFN.zero

theorem eliminate (p q : Fin 3 → ℝ) (w : ℝ)
    (hp : evalQ p w = 0) (hq : evalQ q w = 0) : eliminant p q = 0 :=
  RandomCFN.eliminate p q w hp hq

theorem nonzero : eliminant ![1,2,1] ![-1,-3,0] = 4 :=
  RandomCFN.nonzero

theorem invariant (u v s t m L δ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (gap : u*v ≤ s*t)
    (first : m-δ ≤ u) (second : m-δ ≤ v) (third : s ≤ L+δ) (last : t ≤ L+δ) :
    (m-L)/2 ≤ δ :=
  RandomCFN.invariant u v s t m L δ hs ht gap first second third last

theorem interval (w p q : ℝ) (a : 46/100 ≤ w) (b : w ≤ 54/100)
    (c : 22/100 ≤ p) (d : p ≤ 33/100) (e : 0 ≤ q) (f : q ≤ (15/1000)^2) :
    1/10 ≤ w*p + (1-w)*q ∧ w*p + (1-w)*q ≤ 18/100 :=
  RandomCFN.interval w p q a b c d e f

theorem certificate (m M L E : ℝ) (hm : 1/10 ≤ m) (h : m ≤ M)
    (hi : M ≤ 18/100) (l : L = 15/1000) (loss : E ≤ L^2+(m*M)^2) :
    E < (1-M)^2*((m-L)/2)^2 ∧
    E < ((1-M)^2-2*L)*((m-L)^2/8) :=
  RandomCFN.certificate m M L E hm h hi l loss

theorem mass (p : ℝ) (h : 8/100 ≤ p) :
    (1:ℝ)/10^10 < 4 * (8/100) * (15/1000)^4 * p^2 :=
  RandomCFN.mass p h

open Filter Topology
variable {X : Type*}

theorem bracket (R W : Set X) (score lo hi : X → ℝ)
    (l : ∀ x, lo x ≤ score x) (h : ∀ x, score x ≤ hi x) :
    ((∃ w ∈ W, ∀ r ∈ R, hi r < lo w) → (∃ w ∈ W, ∀ r ∈ R, score r < score w)) ∧
    ((∃ w ∈ W, ∀ r ∈ R, score r < score w) →
     (∃ w ∈ W, ∀ r ∈ R, w ≠ r ∧ lo r < hi w)) :=
  RandomCFN.bracket R W score lo hi l h

theorem winning (R W : Set X) (finite : R.Finite) (score : X → ℝ) (lo hi : ℕ → X → ℝ)
    (l : ∀ x, Tendsto (fun i => lo i x) atTop (𝓝 (score x)))
    (h : ∀ x, Tendsto (fun i => hi i x) atTop (𝓝 (score x)))
    (win : ∃ w ∈ W, ∀ r ∈ R, score r < score w) :
    ∀ᶠ i in atTop, ∃ w ∈ W, ∀ r ∈ R, hi i r < lo i w :=
  RandomCFN.winning R W finite score lo hi l h win

theorem losing (R W : Set X) (finite : W.Finite) (score : X → ℝ) (lo hi : ℕ → X → ℝ)
    (l : ∀ x, Tendsto (fun i => lo i x) atTop (𝓝 (score x)))
    (h : ∀ x, Tendsto (fun i => hi i x) atTop (𝓝 (score x)))
    (r : X) (a : r ∈ R) (strict : ∀ w ∈ W, w ≠ r → score w < score r) :
    ∀ᶠ i in atTop, ¬ ∃ w ∈ W, ∀ y ∈ R, w ≠ y ∧ lo i y < hi i w :=
  RandomCFN.losing R W finite score lo hi l h r a strict

end RandomCFNChallenge
