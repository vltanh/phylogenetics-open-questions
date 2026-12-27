module
public import RateHull.Bounds
public section

namespace RateHullChallenge
open RateHull Finset
open scoped Classical
theorem ratio {f a b : ℝ} (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) :
    lake f a b = -Real.log (f / Real.sqrt (a*b)) :=
  RateHull.ratio hf ha hb

theorem join {k : Type} [Fintype k] [DecidableEq k] (F G B : Matrix k k ℝ)
    (p : 0 < F.det) (q : 0 < G.det) (h : 0 < B.det) (a c : ℝ) :
    lake (F * B⁻¹ * G).det a c = lake F.det a B.det + lake G.det B.det c :=
  RateHull.join F G B p q h a c

theorem path {ι E : Type} [Fintype ι] (w d : ι → ℝ) (edge : E → ι → ℝ)
    (P : Finset E) (h : ∀ i, d i = ∑ e ∈ P, edge e i) :
    mix w d = ∑ e ∈ P, mix w (edge e) :=
  RateHull.path w d edge P h

theorem quartet {ι : Type} [Fintype ι] (w a b c d e : ι → ℝ)
    (pos : ∀ i, 0 ≤ w i) (good : ∀ i, 0 ≤ e i)
    (active : ∃ i, 0 < w i ∧ 0 < e i) :
    mix w (a+b) + mix w (c+d) < mix w (a+c+e) + mix w (b+d+e) ∧
    mix w (a+c+e) + mix w (b+d+e) = mix w (a+d+e) + mix w (b+c+e) :=
  RateHull.quartet w a b c d e pos good active

theorem remove {k : Type} [Fintype k] (F V Q : Matrix k k ℝ) (p : ℝ) (lt : p < 1)
    (observed : F = p • Q + (1-p) • V) :
    (1-p)⁻¹ • (F - p • Q) = V :=
  RateHull.remove F V Q p lt observed

theorem increasing {ι : Type} [Fintype ι] (w r : ι → ℝ)
    (pos : ∀ i, 0 ≤ w i) (rate : ∀ i, 0 ≤ r i)
    (active : ∃ i, 0 < w i ∧ 0 < r i) : StrictMono (entry w r) :=
  RateHull.increasing w r pos rate active

theorem recovered {I : Type} [Fintype I] (m : ℝ → ℝ) (inv : ℝ → ℝ)
    (recover : Function.LeftInverse inv m) (eigen : I → ℝ) (t : ℝ) :
    -(∑ i, inv (m (t * eigen i))) = -t * ∑ i, eigen i :=
  RateHull.recovered m inv recover eigen t

theorem atomic {R D : Type} [Fintype D] (f : R → D → ℝ) (v : D → ℝ) :
    v ∈ convexHull ℝ (Set.range f) ↔
      ∃ (I : Type) (_ : Fintype I) (r : I → R) (w : I → ℝ),
        Fintype.card I ≤ Fintype.card D + 1 ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • f (r i) = v :=
  RateHull.atomic f v

theorem expectation {R D : Type} [MeasurableSpace R] [Fintype D]
    (f : R → D → ℝ) (μ : MeasureTheory.Measure R) [MeasureTheory.IsProbabilityMeasure μ]
    (int : MeasureTheory.Integrable f μ)
    (closed : IsClosed (convexHull ℝ (Set.range f))) :
    ∃ (I : Type) (_ : Fintype I) (r : I → R) (w : I → ℝ),
      Fintype.card I ≤ Fintype.card D + 1 ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • f (r i) = ∫ a, f a ∂μ :=
  RateHull.expectation f μ int closed

theorem sharp {X Y Z : Type} (obs : X → Y) (goal : X → Z) (out : Y → Set Z) :
    (∀ x, goal x ∈ out (obs x)) ↔ ∀ y, compatible obs goal y ⊆ out y :=
  RateHull.sharp obs goal out

theorem uniform {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] [MetricSpace Z] (obs : X → Y) (goal : X → Z)
    (co : Continuous obs) (cg : Continuous goal) (y : Y) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, dist (obs x) y < δ →
      ∃ z ∈ compatible obs goal y, dist (goal x) z < ε :=
  RateHull.uniform obs goal co cg y pos

theorem nonsingular {n : ℕ} {c z : Fin n → ℝ} (non : ∀ i, c i ≠ 0)
    (inj : Function.Injective z) : (scaled c z).det ≠ 0 :=
  RateHull.nonsingular non inj

theorem translated {n : ℕ} (a u : Fin n → ℝ) (s : ℝ) (hs : 0 < s)
    (sep : Function.Injective u) (non : ∀ i, a i ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (law : ∀ i j, A i j = a i * Real.exp (-(u i)*s*j.val)) :
    A.det ≠ 0 :=
  RateHull.translated a u s hs sep non A law

theorem adjust {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ)
    (ca : ContinuousAt A 0) (cb : ContinuousAt b 0)
    (det : (A 0).det ≠ 0) (zero : b 0 = 0)
    {ε : ℝ} (bound : 0 < ε) :
    ∀ᶠ t in nhds (0 : ℝ), ∃ x, ‖x‖ < ε ∧ (A t).mulVec x = b t :=
  RateHull.adjust A b ca cb det zero bound

theorem common {n : ℕ} {T : Type} [Finite T]
    (A : T → ℝ → Matrix (Fin n) (Fin n) ℝ) (b : T → ℝ → Fin n → ℝ)
    (ca : ∀ i, ContinuousAt (A i) 0) (cb : ∀ i, ContinuousAt (b i) 0)
    (det : ∀ i, (A i 0).det ≠ 0) (zero : ∀ i, b i 0 = 0)
    {ε : ℝ} (bound : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ ∀ i, ∃ x, ‖x‖ < ε ∧ (A i t).mulVec x = b i t :=
  RateHull.common A b ca cb det zero bound

theorem disguise {n : ℕ} {T X K : Type} [Finite T] [AddCommGroup X] [Module ℝ X]
    (F : T → ℝ → X →ₗ[ℝ] (Fin n → ℝ)) (mom : X →ₗ[ℝ] (K → ℝ))
    (p : X) (h : Fin n → X) (accept : X → Prop) (y : Fin n → ℝ)
    (base : ∀ i, F i 0 p = y) (vanish : ∀ j, mom (h j) = 0)
    (cp : ∀ i, ContinuousAt (fun t => F i t p) 0)
    (ch : ∀ i j, ContinuousAt (fun t => F i t (h j)) 0)
    (a u : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (sep : Function.Injective u)
    (non : ∀ k, a k ≠ 0)
    (law : ∀ i k j, F i 0 (h j) k = a k * Real.exp (-(u k)*s*j.val))
    {ε : ℝ} (bound : 0 < ε)
    (safe : ∀ x : Fin n → ℝ, ‖x‖ < ε → accept (p + ∑ j, x j • h j)) :
    ∃ t, 0 < t ∧ t < ε ∧ ∀ i, ∃ q, accept q ∧ mom q = mom p ∧ F i t q = y :=
  RateHull.disguise F mom p h accept y base vanish cp ch a u s hs sep non law bound safe

theorem ambiguity {X Y Z : Type} (obs : X → Y) (target : X → Z) (x x' : X)
    (eq : obs x = obs x') (diff : target x ≠ target x') :
    ¬ ∃ estimate : Y → Z, ∀ a, estimate (obs a) = target a :=
  RateHull.ambiguity obs target x x' eq diff

theorem exampleValues (v : ℕ → ℝ)
    (defn : ∀ t, v t = ((19/20 : ℝ)^t + (1/2 : ℝ)^t)/2) :
    v 12 ^ 2 < v 11 ^ 2 ∧ v 11 ^ 2 < v 21 * v 3 :=
  RateHull.exampleValues v defn

theorem power {p u v : ℝ} (bv : 0 ≤ v) (pos : 0 < u) (ord : v ≤ u)
    (cube : v^3 < p * u^3) {m : ℕ} (hm : 3 ≤ m) :
    v^m < p * u^m :=
  RateHull.power bv pos ord cube hm

theorem moment {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (f : I → J → ℝ)
    (p u v : ℝ) (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1)
    (bv : 0 ≤ v) (bu : 0 < u) (ord : v ≤ u) (cube : v^3 < p * u^3)
    (bound : ∀ i j, |f i j| ≤ v) (size : 3 ≤ Fintype.card J) :
    0 < p * u ^ Fintype.card J + ∑ i, w i * ∏ j, f i j :=
  RateHull.moment w f p u v pos mass bv bu ord cube bound size

theorem star {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (f : I → J → ℝ)
    (u : J → ℝ) (r : ℝ) :
    ∑ i, w i * ∏ j, (Real.exp (-r*u j) * f i j) =
      Real.exp (-r * ∑ j, u j) * ∑ i, w i * ∏ j, f i j :=
  RateHull.star w f u r

theorem cover {X Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (obs : X → Y) (goal : X → Z) (net : Set X) (x : X) (y : Y)
    (a b : ℝ) (mesh : ∀ u, ∃ v ∈ net, dist (obs v) (obs u) ≤ b ∧ dist (goal v) (goal u) ≤ b)
    (error : dist (obs x) y ≤ a) :
    ∃ v ∈ net, dist (obs v) y ≤ a+b ∧ dist (goal v) (goal x) ≤ b :=
  RateHull.cover obs goal net x y a b mesh error

theorem residual {X Y : Type} [MetricSpace Y]
    (obs : X → Y) (v : X) (y z : Y)
    (a b : ℝ) (data : dist y z ≤ a) (kept : dist (obs v) y ≤ a+b) :
    dist (obs v) z ≤ 2*a+b :=
  RateHull.residual obs v y z a b data kept

theorem productLoss {x y : ℝ} (x1 : x ≤ 1) (y1 : y ≤ 1) :
    1 - x*y ≤ 1-x + (1-y) :=
  RateHull.productLoss x1 y1

theorem noJump {x y z H : ℝ} (hx : 0 ≤ x)
    (le : y ≤ 1) (det : z ≤ x*y) (stay : H ≤ 1-x) :
    H ≤ 1-z :=
  RateHull.noJump hx le det stay

theorem defect {m : ℕ} {s : ℝ} (low : -1 ≤ s)
    (fixed : m = 0 → s = 1) (single : m = 1 → s = 0) :
    1-s ≤ (m : ℝ) :=
  RateHull.defect low fixed single

theorem defectMean {I : Type} [Fintype I] (w s : I → ℝ) (m : I → ℕ)
    (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (low : ∀ i, -1 ≤ s i) (fixed : ∀ i, m i = 0 → s i = 1)
    (single : ∀ i, m i = 1 → s i = 0) :
    1-mix w s ≤ mix w (fun i => m i) :=
  RateHull.defectMean w s m pos mass low fixed single

theorem offDiagonal {x y H γ : ℝ} (x1 : x ≤ 1) (y1 : y ≤ 1)
    (pos : 0 ≤ γ) (first : γ*(1-x) ≤ H) (second : γ*(1-y) ≤ H) :
    γ*(1-x*y) ≤ 2*H :=
  RateHull.offDiagonal x1 y1 pos first second

theorem inclusion {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sub : c ≤ a+b) :
    1-Real.exp (-2*c) ≤ (1-Real.exp (-2*a)) + (1-Real.exp (-2*b)) :=
  RateHull.inclusion ha hb sub

theorem cross {a b c A B C γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sub : c ≤ a+b)
    (pos : 0 ≤ γ) (left : γ*(1-Real.exp (-2*a)) ≤ 2*A)
    (right : γ*(1-Real.exp (-2*b)) ≤ 2*B)
    (lower : C ≤ 1-Real.exp (-2*c)) : γ*C ≤ 2*(A+B) :=
  RateHull.cross ha hb sub pos left right lower

theorem average {I : Type} [Fintype I] (w A B C : I → ℝ) (γ : ℝ)
    (pos : ∀ i, 0 ≤ w i) (h : ∀ i, γ * C i ≤ 2 * (A i + B i)) :
    γ * mix w C ≤ 2 * (mix w A + mix w B) :=
  RateHull.average w A B C γ pos h

theorem lawAverage {I : Type} [MeasurableSpace I] (μ : MeasureTheory.Measure I)
    (A B C : I → ℝ) (γ : ℝ)
    (a : MeasureTheory.Integrable A μ) (b : MeasureTheory.Integrable B μ)
    (c : MeasureTheory.Integrable C μ)
    (h : ∀ᵐ i ∂μ, γ * C i ≤ 2 * (A i + B i)) :
    γ * (∫ i, C i ∂μ) ≤ 2 * ((∫ i, A i ∂μ) + ∫ i, B i ∂μ) :=
  RateHull.lawAverage μ A B C γ a b c h

theorem margin {γ A B C L U V : ℝ} (pos : 0 ≤ γ)
    (l : L ≤ C) (u : A ≤ U) (v : B ≤ V)
    (gap : 2*(U+V) < γ*L) :
    ¬ γ*C ≤ 2*(A+B) :=
  RateHull.margin pos l u v gap

end RateHullChallenge
