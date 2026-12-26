module
public import HitSpectrum.Limits
public section

namespace HitSpectrumChallenge
open HitSpectrum Finset Real Filter Topology
open scoped Classical Matrix
theorem equation {S : Type} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) (exit fee : S → ℝ) (root : S → ℝ) (f : S → ℝ) :
    operator Q exit fee *ᵥ f = root ↔
      ∀ i, (exit i + fee i)*f i = root i + ∑ j, Q i j * f j :=
  HitSpectrum.equation Q exit fee root f

theorem unwind {S : Type} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) (exit fee : S → ℝ) (root : S → ℝ) (rank : S → ℕ) (down : ∀ i j, Q i j ≠ 0 → rank j < rank i) (pos : ∀ i, 0 < exit i + fee i) (f : S → ℝ) (law : operator Q exit fee *ᵥ f = root)
    (k : ℕ) (i : S) (hi : rank i < k) :
    f i = descend Q exit fee root k i :=
  HitSpectrum.unwind Q exit fee root rank down pos f law k i hi

theorem invertible {S : Type} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) (exit fee : S → ℝ) (rank : S → ℕ) (down : ∀ i j, Q i j ≠ 0 → rank j < rank i) (pos : ∀ i, 0 < exit i + fee i) : IsUnit (operator Q exit fee) :=
  HitSpectrum.invertible Q exit fee rank down pos

theorem resolver {S : Type} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) (exit fee : S → ℝ) (root : S → ℝ) (rank : S → ℕ) (down : ∀ i j, Q i j ≠ 0 → rank j < rank i) (pos : ∀ i, 0 < exit i + fee i) (k : ℕ) (i : S) (hi : rank i < k) :
    ((operator Q exit fee)⁻¹ *ᵥ root) i = descend Q exit fee root k i :=
  HitSpectrum.resolver Q exit fee root rank down pos k i hi

theorem admissible {S : Type} (exit : S → ℝ) {I : Type} [Fintype I] (a : S → I → ℝ) (z : I → ℝ) (r : ℝ)
    (rate : 0 ≤ r) (hz : ∀ i, z i ≤ 1) (ha : ∀ s i, 0 ≤ a s i)
    (ex : ∀ i, 0 < exit i) (i : S) :
    0 < exit i + penalty a z r i :=
  HitSpectrum.admissible exit a z r rate hz ha ex i

theorem pgf {S I : Type} [DecidableEq S] [Fintype S] [Fintype I] (Q : Matrix S S ℝ)
    (exit root : S → ℝ) (rank : S → ℕ)
    (down : ∀ i j, Q i j ≠ 0 → rank j < rank i)
    (a : S → I → ℝ) (z : I → ℝ) (r : ℝ)
    (rate : 0 ≤ r) (hz : ∀ i, z i ≤ 1) (ha : ∀ s i, 0 ≤ a s i)
    (ex : ∀ i, 0 < exit i) (f : S → ℝ)
    (law : ∀ s, (exit s + penalty a z r s) * f s = root s + ∑ j, Q s j * f j) :
    f = (operator Q exit (penalty a z r))⁻¹ *ᵥ root :=
  HitSpectrum.pgf Q exit root rank down a z r rate hz ha ex f law

theorem two (θ z f : ℝ) (h : 0 ≤ θ) (hz : z ≤ 1) :
    (1+θ/2*(2*(1-z)))*f = 1 ↔ f = 1/(1+θ*(1-z)) :=
  HitSpectrum.two θ z f h hz

theorem comparison {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ) (c : ℝ) (positive : ∀ i j, 0 ≤ B i j) (gap : ∀ i, (∑ j, B i j) < c) (x y : S → ℝ)
    (le : operator B (fun _ => c) 0 *ᵥ x ≤ operator B (fun _ => c) 0 *ᵥ y) :
    x ≤ y :=
  HitSpectrum.comparison B c positive gap x y le

theorem nonsingular {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ) (c : ℝ) (positive : ∀ i j, 0 ≤ B i j) (gap : ∀ i, (∑ j, B i j) < c) : IsUnit (operator B (fun _ => c) 0) :=
  HitSpectrum.nonsingular B c positive gap

theorem branch {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ) (c : ℝ) (positive : ∀ i j, 0 ≤ B i j) (gap : ∀ i, (∑ j, B i j) < c) (K : Matrix S S ℝ) (e : ℝ)
    (law : ∀ i j, c*K i j = (if i = j then e else 0) + ∑ l, B i l*K l j) :
    K = (operator B (fun _ => c) 0)⁻¹ * Matrix.diagonal (fun _ => e) :=
  HitSpectrum.branch B c positive gap K e law

theorem mass {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ) (c : ℝ) (positive : ∀ i j, 0 ≤ B i j) (gap : ∀ i, (∑ j, B i j) < c) (K : Matrix S S ℝ) (e b : ℝ) (row : ∀ i, (∑ j, B i j) = b) (strict : b < c)
    (law : ∀ i j, c*K i j = (if i = j then e else 0) + ∑ l, B i l*K l j) :
    ∀ i, (∑ j, K i j) = e/(c-b) :=
  HitSpectrum.mass B c positive gap K e b row strict law

theorem disjointCounts {I A : Type} [DecidableEq A] [Fintype A]
    (s : Finset I) (blocks : I → Finset A) (d : (s : Set I).PairwiseDisjoint blocks)
    (tip : A) (free : ∀ i ∈ s, tip ∉ blocks i) (hit : s.Nonempty)
    (pos : ∀ i ∈ s, (blocks i).Nonempty) :
    (s.biUnion blocks).card = ∑ i ∈ s, (blocks i).card ∧
      0 < (s.biUnion blocks).card ∧ (s.biUnion blocks).card < Fintype.card A :=
  HitSpectrum.disjointCounts s blocks d tip free hit pos

theorem difference {J : Type} [Fintype J] (k : J → ℕ) :
    (∑ j, k j) = (∑ j, if k j = 0 then 0 else 1) + ∑ j, hidden (k j) :=
  HitSpectrum.difference k

theorem equality {J I : Type} [Fintype J] [Fintype I] (k : J → ℕ)
    (e o : J → I → ℕ) (events : ∀ j, (∑ i, e j i) = k j)
    (sites : ∀ j, (∑ i, o j i) ≤ 1)
    (single : ∀ j, k j ≤ 1 → e j = o j) :
    (∀ i, (∑ j, e j i) = ∑ j, o j i) ↔ ∀ j, k j ≤ 1 :=
  HitSpectrum.equality k e o events sites single

theorem poissonLoss (k l : ℕ) (h : k ≤ l) :
    hidden k ≤ hidden l ∧
      2*(hidden l-hidden k) ≤ l*(l-1)-k*(k-1) :=
  HitSpectrum.poissonLoss k l h

theorem psiDeriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt psi (x/(1+x)) x :=
  HitSpectrum.psiDeriv x hx

theorem upper (x : ℝ) (hx : 0 ≤ x) : psi x ≤ x^2/2 :=
  HitSpectrum.upper x hx

theorem remainder (x : ℝ) (hx : 0 ≤ x) : x^2/2 - psi x ≤ x^3/3 :=
  HitSpectrum.remainder x hx

theorem lower (x : ℝ) (hx : 0 ≤ x) : x^2/(2*(1+x)) ≤ psi x :=
  HitSpectrum.lower x hx

theorem productLaw {J : Type} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    agreeProb x = exp (-(∑ j, psi (x j))) :=
  HitSpectrum.productLaw x hx

theorem squeeze {J : Type} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (M : ℝ) (small : ∀ j, x j ≤ M) :
    exp (-(∑ j, x j^2)/2) ≤ agreeProb x ∧
      agreeProb x ≤ exp (-(∑ j, x j^2)/(2*(1+M))) :=
  HitSpectrum.squeeze x hx M small

theorem expDiff (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    exp (-a) - exp (-b) ≤ b-a :=
  HitSpectrum.expDiff a b ha h

theorem cubic {J : Type} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    agreeProb x - exp (-(∑ j, x j^2)/2) ≤ (∑ j, x j^3)/3 :=
  HitSpectrum.cubic x hx

theorem oneSite (x : ℝ) (hx : 0 ≤ x) (small : x ≤ 2) :
    (1+x)*exp (-x) - exp (-(x^2/2)) ≤ x^3/3 ∧
    x^2/2*exp (-x) ≤ x^2/2*exp (-(x^2/2)) :=
  HitSpectrum.oneSite x hx small

theorem triples (k : ℕ) (h : 3 ≤ k) : 6 ≤ k*(k-1)*(k-2) :=
  HitSpectrum.triples k h

theorem tail (x : ℝ) (hx : 0 ≤ x) : 1 - (1+x+x^2/2)*exp (-x) ≤ x^3/6 :=
  HitSpectrum.tail x hx

theorem eventBound (x a b p q : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hp : p ≤ 1) (hq : 0 ≤ q)
    (left : p ≤ a*((1+x)*exp (-x)) + b*(x^2/2*exp (-x)) + (1-(1+x+x^2/2)*exp (-x)))
    (right : a*exp (-(x^2/2)) + b*(x^2/2*exp (-(x^2/2))) ≤ q) :
    p - q ≤ x^3/2 :=
  HitSpectrum.eventBound x a b p q hx ha ha' hb hp hq left right

theorem exceptional {J : Type} [Fintype J] (x : J → ℝ)
    (s : Finset J) (m : ℝ) (bound : ∀ j ∈ s, x j ≤ m) (pos : 0 ≤ m) :
    (∑ j ∈ s, x j^3)/2 ≤ m*(∑ j, x j^2)/2 :=
  HitSpectrum.exceptional x s m bound pos

theorem moment (m t a b : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (h : a^2 ≤ 2*t^2) (g : b ≤ 2*t^2) :
    (2*m*a+b)/2 ≤ 2*t*m+t^2 :=
  HitSpectrum.moment m t a b hm ht h g

theorem variation {J : Type} [Fintype J] (x : J → ℝ) (t m q c a b d : ℝ)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hq : 0 ≤ q) (h : a^2 ≤ 2*t^2) (g : b ≤ 2*t^2)
    (cov : c ≤ t*m+t^2)
    (coupling : d ≤ 2*q*c + q*((2*m*a+b)/2) + (∑ j, x j^3)/2) :
    d ≤ q*(4*t*m+3*t^2) + (∑ j, x j^3)/2 :=
  HitSpectrum.variation x t m q c a b d hm ht hq h g cov coupling

theorem telescoping (n : ℕ) :
    (∑ i ∈ range n, 1/((i+1:ℝ)*(i+2))) = 1-1/(n+1:ℝ) :=
  HitSpectrum.telescoping n

theorem moments (n : ℕ) :
    (∑ i ∈ range n, 1/(i+1:ℝ)^2) ≤ 2 ∧
    (∑ i ∈ range n, 1/((i+1:ℝ)^2*(i+2))) ≤ 1 :=
  HitSpectrum.moments n

theorem critical (R h m d : ℕ → ℝ) (r : ℝ)
    (limitR : Tendsto R atTop (𝓝 r)) (limith : Tendsto h atTop (𝓝 0))
    (limitm : Tendsto m atTop (𝓝 0))
    (pos : ∀ n, 0 ≤ d n)
    (bound : ∀ n, d n ≤ R n * (4*h n + 3*(h n)^2 + m n/2)) :
    Tendsto d atTop (𝓝 0) :=
  HitSpectrum.critical R h m d r limitR limith limitm pos bound

theorem supercritical (s d δ : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0))
    (low : ∀ n, 0 ≤ d n)
    (high : ∀ n, d n ≤ δ n + exp (-(s n)^2/(8+4*s n))) :
    Tendsto d atTop (𝓝 0) :=
  HitSpectrum.supercritical s d δ hs hd low high

end HitSpectrumChallenge
