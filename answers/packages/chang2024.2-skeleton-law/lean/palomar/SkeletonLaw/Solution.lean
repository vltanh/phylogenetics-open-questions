module
public import SkeletonLaw.Concentration
public section

namespace SkeletonLawChallenge
open SkeletonLaw Finset Real Filter Topology
open scoped Classical
theorem relocation {I O : Type*} (s : Finset I) (t : Finset O)
    (take : I → O) (p : I → ℝ) (q : O → ℝ) (D : ℝ)
    (fit : ∀ i ∈ s, take i ∈ t) (inj : Set.InjOn take s)
    (bound : ∀ i ∈ s, p i ≤ D * q (take i))
    (pos : ∀ o ∈ t, 0 ≤ D * q o) :
    ∑ i ∈ s, p i ≤ D * ∑ o ∈ t, q o :=
  SkeletonLaw.relocation s t take p q D fit inj bound pos

theorem fixedRoot (p c : ℕ → ℝ) (ρ : ℝ) (hr : 0 < ρ)
    (pc : ∀ k, 0 < c k) (step : ∀ k, p k * ρ * ratio c k ≤ p (k+1))
    (k j : ℕ) : p k * (ρ^j * c (k+j)) ≤ p (k+j) * c k :=
  SkeletonLaw.fixedRoot p c ρ hr pc step k j

theorem escape (p c : ℕ → ℝ) (ρ b : ℝ) (hr : 0 < ρ) (hb : 0 < b)
    (pc : ∀ k, 0 < c k) (pp : ∀ k, 0 ≤ p k) (lower : ∀ k, b ≤ ρ^k * c k)
    (step : ∀ k, p k * ρ * ratio c k ≤ p (k+1))
    (total : ∀ k n, ∑ j ∈ range n, p (k+j) ≤ 1) (k : ℕ) : p k = 0 :=
  SkeletonLaw.escape p c ρ b hr hb pc pp lower step total k

theorem early (R M ρ x q : ℝ) (near : x*M ≤ R) (bound : R ≤ ρ*M*q)
    (hm : 0 < M) (hr : 0 < ρ) : 1-q ≤ (ρ-x)/ρ :=
  SkeletonLaw.early R M ρ x q near bound hm hr

theorem late (h : ℕ → ℕ) (m s : ℕ) (fit : s ≤ m) (pos : 0 < m)
    (bounds : ∀ i < s, 1 ≤ h i ∧ h i ≤ m-i) :
    (∏ i ∈ range s, (1 - 1 / (h i : ℝ))) ≤ ((m:ℝ)-s)/m :=
  SkeletonLaw.late h m s fit pos bounds

theorem balance (n t κ e s b k : ℕ) (tree : 1 + 2*t + e + κ = t+n+2*κ)
    (children : b + κ + 1 = n+t) (visible : k+s = κ + b)
    (ordinary : t ≤ b) :
    b-t = defect n κ ∧ 3*(n-1)-k = defect n κ + e + s :=
  SkeletonLaw.balance n t κ e s b k tree children visible ordinary

theorem localWeight (t : ℕ) (f e : ℝ) (ht : 2 ≤ t)
    (hf : f = 0 ∨ f = 1) (he : e = 0 ∨ e = 1) :
    0 < localRatio t f e ∧ localRatio t f e ≤ 1 :=
  SkeletonLaw.localWeight t f e ht hf he

theorem intensity (x C D E X Λ : ℝ)
    (hx : 0 < x) (hd : 0 < D) (hX : 0 < X) (hL : 0 < Λ)
    (eq : X = x - C / D) :
    X/x * (1-X/x) / (Λ*X/D) * (Λ*C*E / D^3) = C^2 * E / (x^2 * D^3) :=
  SkeletonLaw.intensity x C D E X Λ hx hd hX hL eq

theorem optIdentity (x C D X Λ r P : ℝ) (hd : 0 < D) (hX : 0 < X)
    (hL : 0 < Λ) (hc : 0 < C) (hp : P = -log X) (hr : r = x*D/C-1) :
    r*P + log C + log (D/C) + log (Λ*X/D) = log Λ + (x*D/C-2)*P :=
  SkeletonLaw.optIdentity x C D X Λ r P hd hX hL hc hp hr

theorem tangent (y a : ℝ) (hy : 0 < y) (ha : 0 < a) :
    0 ≤ y/a-1-log (y/a) ∧
    log y = log a + (y-a)/a - (y/a-1-log (y/a)) :=
  SkeletonLaw.tangent y a hy ha

theorem margin (s : Finset ℕ) (p : ℕ → ℝ) (a b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (ha : 0 ≤ a) (hb : a ≤ b)
    (small : ∀ i ∈ s, p i ≤ b) :
    |a * (∏ i ∈ s, (1-p i)) - a| ≤ s.card * b^2 :=
  SkeletonLaw.margin s p a b hp ha hb small

theorem counts {I : Type*} [DecidableEq I] (s a : Finset I) (sub : a ⊆ s) (w : I → ℝ) :
    (∑ i ∈ s, w i * hit a i) = ∑ i ∈ a, w i :=
  SkeletonLaw.counts s a sub w

theorem repeats {I : Type*} [DecidableEq I] (s a : Finset I) (sub : a ⊆ s) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, hit a i * hit a j) = (a.card:ℝ)*(a.card-1:ℝ) :=
  SkeletonLaw.repeats s a sub

theorem point {I : Type*} [DecidableEq I] (s a : Finset I) (sub : a ⊆ s)
    (w : I → ℝ) (u : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (empty : a = ∅ → u = 1) (one : ∀ i, a = {i} → u = 1 - w i) :
    |u - (1 - ∑ i ∈ s, w i * hit a i)| ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, hit a i * hit a j :=
  SkeletonLaw.point s a sub w u hw hu empty one

theorem deviation {I : Type*} (s : Finset I) (p f g h : I → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ p i) (gap : ∀ i ∈ s, |f i - g i| ≤ h i) :
    |mass s p f - mass s p g| ≤ mass s p h :=
  SkeletonLaw.deviation s p f g h pos gap

theorem swap {I J : Type*} (s : Finset I) (q : Finset J) (p : I → ℝ) (f : J → I → ℝ) :
    mass s p (fun i => ∑ j ∈ q, f j i) = ∑ j ∈ q, mass s p (f j) :=
  SkeletonLaw.swap s q p f

theorem lin {I J : Type*} (s : Finset I) (q : Finset J) (p : I → ℝ) (f : J → I → ℝ)
    (w : J → ℝ) (norm : ∑ i ∈ s, p i = 1) :
    mass s p (fun i => 1 - ∑ j ∈ q, w j * f j i) =
      1 - ∑ j ∈ q, w j * mass s p (f j) :=
  SkeletonLaw.lin s q p f w norm

theorem blockMean {I J : Type*} [DecidableEq J] (s : Finset I) (q : Finset J)
    (p : I → ℝ) (a : I → Finset J) (u : I → ℝ) (w b : J → ℝ) (e d : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ p i) (norm : ∑ i ∈ s, p i = 1) (hd : 0 ≤ d)
    (sub : ∀ i ∈ s, a i ⊆ q) (hw : ∀ j ∈ q, 0 ≤ w j ∧ w j ≤ 1)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) (empty : ∀ i ∈ s, a i = ∅ → u i = 1)
    (one : ∀ i ∈ s, ∀ j, a i = {j} → u i = 1 - w j)
    (single : ∀ j ∈ q, |mass s p (fun i => hit (a i) j) - b j| ≤ e)
    (pair : ∀ j ∈ q, ∀ k ∈ q.erase j,
      mass s p (fun i => hit (a i) j * hit (a i) k) ≤ d) :
    |mass s p u - (1 - ∑ j ∈ q, w j * b j)| ≤ q.card * e + q.card^2 * d :=
  SkeletonLaw.blockMean s q p a u w b e d pos norm hd sub hw hu empty one single pair

theorem oneStep (x : ℝ) (hx : 0 ≤ x) : |(1-x) - exp (-x)| ≤ x^2 :=
  SkeletonLaw.oneStep x hx

theorem prodBound {I : Type*} (s : Finset I) (u b e : I → ℝ)
    (unit : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) (pos : ∀ i ∈ s, 0 ≤ b i)
    (err : ∀ i ∈ s, |u i - (1 - b i)| ≤ e i) :
    |(∏ i ∈ s, u i) - exp (-(∑ i ∈ s, b i))| ≤ ∑ i ∈ s, (e i + b i^2) :=
  SkeletonLaw.prodBound s u b e unit pos err

theorem expGap (x y : ℝ) (p : 0 ≤ x) (q : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x-y| :=
  SkeletonLaw.expGap x y p q

theorem constant (P : Profile) (x : ℝ) : mass P.rows P.p (fun _ => x) = x :=
  SkeletonLaw.constant P x

theorem factorBounds (P : Profile) (v : ℝ) (hv : 0 ≤ v) (hi : v ≤ 1)
    (i : ℕ) (r : i ∈ P.rows) (j : ℕ) (s : j ∈ P.blocks i) :
    0 ≤ factor P v i j ∧ factor P v i j ≤ 1 ∧ 1 - factor P v i j ≤ risk P i j :=
  SkeletonLaw.factorBounds P v hv hi i r j s

theorem omitRisk (s t : Finset ℕ) (sub : t ⊆ s) (u d : ℕ → ℝ)
    (unit : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 ∧ 1 - u i ≤ d i) :
    |(∏ i ∈ s, u i) - ∏ i ∈ t, u i| ≤ ∑ i ∈ s \ t, d i :=
  SkeletonLaw.omitRisk s t sub u d unit

theorem transfer (P : Profile) (W : Window) (v L ε : ℝ)
    (hv : 0 ≤ v) (hi : v ≤ 1) (hl : 0 ≤ L) (he : 0 ≤ ε) (h : Estimates P W v L ε) :
    |partition P v - exp (-L)| ≤ 4*ε :=
  SkeletonLaw.transfer P W v L ε hv hi hl he h

theorem transform (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B)
    (v : ℝ) (hv : 0 ≤ v) (hi : v ≤ 1) :
    Tendsto (fun n => series (normalized V a n) (n-1) v) atTop (𝓝 (mg A B v)) :=
  SkeletonLaw.transform P W V a A B p q eq bounds v hv hi

theorem recovery (w : ℕ → ℝ) (m k : ℕ) (v : ℝ) (lv : 0 < v) (hv : v ≤ 1)
    (pos : ∀ i ≤ m, 0 ≤ w i) (fit : k ≤ m) :
    |(series w m v - ∑ i ∈ range k, w i * v^i) / v^k - w k| ≤ v * series w m 1 :=
  SkeletonLaw.recovery w m k v lv hv pos fit

theorem targetBound (A B v : ℝ) (k : ℕ) (hB : 0 ≤ B) (lv : 0 < v) (hi : B*v ≤ 1) :
    |(mg A B v - ∑ i ∈ range k, target A B i * v^i) / v^k - target A B k| ≤
      (exp (-A) * B^(k+1) * ((k+1).succ / (((k+1).factorial:ℝ) * (k+1:ℕ)))) * v :=
  SkeletonLaw.targetBound A B v k hB lv hi

theorem coefficients (w : ℕ → ℕ → ℝ) (A B : ℝ) (hB : 0 ≤ B)
    (pos : ∀ n i, 0 ≤ w n i)
    (conv : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      Tendsto (fun n => series (w n) (n-1) v) atTop (𝓝 (mg A B v))) (k : ℕ) :
    Tendsto (fun n => w n k) atTop (𝓝 (target A B k)) :=
  SkeletonLaw.coefficients w A B hB pos conv k

theorem total (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B) :
    Tendsto (fun n => (∑ i ∈ range n, V n i) / refs n a) atTop (𝓝 (exp (B-A))) :=
  SkeletonLaw.total P W V a A B p q eq bounds

theorem sector (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B)
    (nonneg : ∀ n i, 0 ≤ V n i) (ha : ∀ i, 0 < a i) (k : ℕ) :
    Tendsto (fun n => V n k / refs n a) atTop (𝓝 (exp (-A)*B^k/k.factorial)) :=
  SkeletonLaw.sector P W V a A B p q eq bounds nonneg ha k

theorem poisson (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B)
    (nonneg : ∀ n i, 0 ≤ V n i) (ha : ∀ i, 0 < a i) (k : ℕ) :
    Tendsto (fun n => V n k / ∑ i ∈ range n, V n i) atTop
      (𝓝 (exp (-B)*B^k/k.factorial)) :=
  SkeletonLaw.poisson P W V a A B p q eq bounds nonneg ha k

theorem relative (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B) :
    Tendsto (fun n => (∑ i ∈ range n, V n i) /
      (exp (B-A) * n.factorial * a (n-1))) atTop (𝓝 1) :=
  SkeletonLaw.relative P W V a A B p q eq bounds

theorem defectTail (V : ℕ → ℝ) (m h : ℕ) (v D : ℝ) (hv : 1 < v)
    (pos : ∀ i ≤ m, 0 ≤ V i) (moment : series V m v ≤ D * series V m 1) :
    (∑ i ∈ (range (m+1)).filter (fun i => h ≤ i), V i) ≤
      D * series V m 1 / v^h :=
  SkeletonLaw.defectTail V m h v D hv pos moment

theorem compare (minimal full relaxed β L : ℝ) (p : 0 < full)
    (lo : exp (-(β*L)) * relaxed ≤ minimal) (hi : full ≤ relaxed) (cert : exp (β*L) < 30) :
    1/30 < minimal/full :=
  SkeletonLaw.compare minimal full relaxed β L p lo hi cert

theorem productComparison (P : Profile) :
    partition P 0 ≤ partition P 1 ∧ partition P 1 ≤ 1 :=
  SkeletonLaw.productComparison P

theorem changeLaw {I : Type*} (bad : Finset I) (w p : I → ℝ)
    (m base loss : ℝ) (comp : ∀ i ∈ bad, w i ≤ exp (base - m*loss) * p i)
    (norm : ∑ i ∈ bad, p i ≤ 1) :
    (∑ i ∈ bad, w i) / exp base ≤ exp (-(m*loss)) :=
  SkeletonLaw.changeLaw bad w p m base loss comp norm

theorem predictable (s : Finset ℕ) (p x y : ℕ → ℝ) (t b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (center : ∑ i ∈ s, p i * exp (t*x i) * y i = 0)
    (bound : ∀ i ∈ s, exp (t*y i) ≤ 1 + t*y i + b) :
    (∑ i ∈ s, p i * exp (t*(x i + y i))) ≤
      (∑ i ∈ s, p i * exp (t*x i)) * (1+b) :=
  SkeletonLaw.predictable s p x y t b hp center bound

end SkeletonLawChallenge
