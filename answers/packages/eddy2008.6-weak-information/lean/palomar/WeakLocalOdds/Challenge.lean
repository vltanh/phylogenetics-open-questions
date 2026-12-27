import Mathlib

set_option autoImplicit false

namespace WeakLocalOddsChallenge


open Filter MeasureTheory
open scoped BigOperators Topology

abbrev Word (A : Type) (L : ℕ) := Fin L → A
abbrev Interval (L : ℕ) := Fin (L + 1) × Fin (L + 1)
abbrev Layout (L h : ℕ) := Fin h → Interval L
abbrev Point (h : ℕ) := Fin (2 * h) → ℝ
abbrev Path := C(ℝ, ℝ)

structure Emissions (A : Type) [Fintype A] where
  background : A → ℝ
  contrast : A → ℝ
  positive : ∀ x, 0 < background x
  normalized : ∑ x, background x = 1
  centered : ∑ x, background x * contrast x = 0
  variance : ∑ x, background x * contrast x ^ 2 = 1

def Allowed (q : ℝ) : Prop := q = 0 ∨ q = 1 / 2

def Admissible {A : Type} [Fintype A] (E : Emissions A) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ x, 0 < 1 + e * E.contrast x

noncomputable def a (q : ℝ) : ℝ := 2 + q / (1 - q)

noncomputable def p (q : ℝ) (L : ℕ) : ℝ := (L : ℝ) / (L + a q)

noncomputable def r (L : ℕ) : ℝ := (L : ℝ) / (L + 1)

noncomputable def fragment (N : ℕ) : ℝ := 2 / ((N : ℝ) * (N + 1))

noncomputable def linker (q : ℝ) (L : ℕ) : ℝ := q * (1 - p q L)

noncomputable def gamma (q : ℝ) (L : ℕ) : ℝ :=
  (1-q) * (1-p q L)^2 * p q L ^ L / ((1-r L) * r L ^ L)

def width {L h : ℕ} (I : Layout L h) (i : Fin h) : ℕ :=
  (I i).2.val - (I i).1.val

def legal {L h : ℕ} (N : ℕ) (I : Layout L h) : Prop :=
  (∀ i, (I i).1 < (I i).2 ∧ width I i ≤ N) ∧
  ∀ i j, i < j → (I i).2 ≤ (I j).1

def covers {L h : ℕ} (I : Layout L h) (t : Fin L) : Prop :=
  ∃ i, (I i).1.val ≤ t.val ∧ t.val < (I i).2.val

noncomputable def layouts (N L h : ℕ) : Finset (Layout L h) := by
  classical
  exact Finset.univ.filter (legal N)

noncomputable def sumLayouts (N L : ℕ) (f : ∀ h, Layout L h → ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 L, ∑ I ∈ layouts N L h, f h I

noncomputable def maxLayouts (N L : ℕ) (f : ∀ h, Layout L h → ℝ) : ℝ :=
  sSup {v | ∃ (h : ℕ) (I : Layout L h), 0 < h ∧ h ≤ L ∧ legal N I ∧ f h I = v}

noncomputable def thetaL (q : ℝ) (N : ℕ) {L h : ℕ} (I : Layout L h) : ℝ :=
  (linker q L ^ (h - 1) / L) *
    ∏ i : Fin h, fragment N * ((N - width I i + 1 : ℕ) : ℝ) / p q L ^ width I i

noncomputable def KLattice (q : ℝ) (N L : ℕ) : ℝ :=
  sumLayouts N L (fun _ I => thetaL q N I)

noncomputable def lengthRatio (q : ℝ) (N L : ℕ) : ℝ :=
  gamma q L * L * KLattice q N L

noncomputable def offset (q : ℝ) (N L : ℕ) : ℝ :=
  Real.log (fragment N / (L * KLattice q N L))

noncomputable def emissionRatio {A : Type} [Fintype A] (E : Emissions A)
    (e : ℝ) {L h : ℕ} (w : Word A L) (I : Layout L h) : ℝ := by
  classical
  exact ∏ t : Fin L, if covers I t then 1 + e * E.contrast (w t) else 1

noncomputable def forwardOdds {A : Type} [Fintype A] (E : Emissions A)
    (q e : ℝ) (N : ℕ) {L : ℕ} (w : Word A L) : ℝ :=
  sumLayouts N L (fun _ I => thetaL q N I * emissionRatio E e w I) / KLattice q N L

noncomputable def forward {A : Type} [Fintype A] (E : Emissions A)
    (q e : ℝ) (N : ℕ) {L : ℕ} (w : Word A L) : ℝ :=
  Real.log (forwardOdds E q e N w)

noncomputable def viterbi {A : Type} [Fintype A] (E : Emissions A)
    (q e : ℝ) (N : ℕ) {L : ℕ} (w : Word A L) : ℝ :=
  Real.log ((gamma q L / lengthRatio q N L) * maxLayouts N L (fun h I =>
    linker q L ^ (h-1) * fragment N ^ h * emissionRatio E e w I /
      p q L ^ (∑ i : Fin h, width I i)))

noncomputable def nullMass {A : Type} [Fintype A] (E : Emissions A)
    {L : ℕ} (w : Word A L) : ℝ :=
  ∏ t : Fin L, E.background (w t)

noncomputable def altMass {A : Type} [Fintype A] (E : Emissions A)
    (q e : ℝ) (N : ℕ) {L : ℕ} (w : Word A L) : ℝ :=
  nullMass E w * forwardOdds E q e N w

noncomputable def matchReverseKL {A : Type} [Fintype A] (E : Emissions A) (e : ℝ) : ℝ :=
  ∑ x, E.background x * (-Real.log (1 + e * E.contrast x))

noncomputable def kl {W : Type} [Fintype W] (P Q : W → ℝ) : ℝ :=
  ∑ w, P w * Real.log (P w / Q w)

noncomputable def tv {W : Type} [Fintype W] (P Q : W → ℝ) : ℝ :=
  (∑ w, |P w - Q w|) / 2

def left {h : ℕ} (i : Fin h) : Fin (2*h) := ⟨2*i.val, by omega⟩

def right {h : ℕ} (i : Fin h) : Fin (2*h) := ⟨2*i.val+1, by omega⟩

def simplex (h : ℕ) : Set (Point h) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Monotone y}

noncomputable def span {h : ℕ} (y : Point h) (i : Fin h) : ℝ := y (right i) - y (left i)

def covered {h : ℕ} (y : Point h) (t : ℝ) : Prop :=
  ∃ i, y (left i) < t ∧ t ≤ y (right i)

noncomputable def length {h : ℕ} (y : Point h) : ℝ := ∑ i : Fin h, span y i

noncomputable def kappa (ρ u : ℝ) : ℝ := 2 * max (ρ-u) 0 / ρ^2

noncomputable def theta (q ρ : ℝ) {h : ℕ} (y : Point h) : ℝ :=
  (q * a q) ^ (h-1) * Real.exp (a q * length y) * ∏ i : Fin h, kappa ρ (span y i)

noncomputable def layoutIntegral (q ρ : ℝ) (f : ∀ h, Point h → ℝ) : ℝ :=
  ∑' k : ℕ, ∫ y in simplex (k+1), theta q ρ y * f (k+1) y

noncomputable def K (q ρ : ℝ) : ℝ := layoutIntegral q ρ (fun _ _ => 1)

noncomputable def average (q ρ : ℝ) (f : ∀ h, Point h → ℝ) : ℝ :=
  layoutIntegral q ρ f / K q ρ

noncomputable def increment {h : ℕ} (z : Path) (y : Point h) : ℝ :=
  ∑ i : Fin h, (z (y (right i)) - z (y (left i)))

noncomputable def limitForward (q ρ τ : ℝ) (z : Path) : ℝ :=
  Real.log (average q ρ (fun _ y =>
    Real.exp (Real.sqrt τ * increment z y - τ * length y / 2)))

def capped (ρ : ℝ) : Set (ℝ × ℝ) :=
  {st | 0 ≤ st.1 ∧ st.1 ≤ st.2 ∧ st.2 ≤ 1 ∧ st.2-st.1 ≤ min 1 ρ}

noncomputable def limitViterbi (q ρ τ : ℝ) (z : Path) : ℝ :=
  sSup ((fun st : ℝ × ℝ => Real.sqrt τ * (z st.2 - z st.1) +
    (a q - τ / 2) * (st.2-st.1)) '' capped ρ)

noncomputable def longest (ρ : ℝ) (z : Path) : ℝ :=
  sSup ((fun s : ℝ => z (s + min 1 ρ) - z s) '' Set.Icc 0 (1 - min 1 ρ))

noncomputable def linearForward (q ρ : ℝ) (z : Path) : ℝ :=
  average q ρ (fun _ y => increment z y)

noncomputable def frequency (q ρ t : ℝ) : ℝ := by
  classical
  exact average q ρ (fun _ y => if covered y t then 1 else 0)

noncomputable def variance (q ρ : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, frequency q ρ t ^ 2

def standardBrownian (μ : Measure Path) : Prop :=
  μ Set.univ = 1 ∧
  ∀ (n : ℕ) (t u : Fin n → ℝ), (∀ i, 0 ≤ t i) →
    (∫ z : Path, Complex.exp (Complex.I *
      ((∑ i : Fin n, u i * z (t i) : ℝ) : ℂ)) ∂μ) =
    (Real.exp (-(∑ i : Fin n, ∑ j : Fin n, u i * u j * min (t i) (t j)) / 2) : ℂ)

def jointLimit {A : Type} [Fintype A] (E : Emissions A) (L : ℕ → ℕ)
    (score : ∀ n, Word A (L n) → ℝ × ℝ) (μ : Measure Path)
    (limit : Path → ℝ × ℝ) : Prop :=
  ∀ test : BoundedContinuousFunction (ℝ × ℝ) ℝ,
    Tendsto (fun n => ∑ w : Word A (L n), nullMass E w * test (score n w)) atTop
      (𝓝 (∫ z : Path, test (limit z) ∂μ))

noncomputable def logTail (μ : Measure Path) (T : Path → ℝ) (u : ℝ) : ℝ :=
  -(Real.log ((μ {z | u ≤ T z}).toReal)) / u^2

def positiveTail (μ : Measure Path) (T : Path → ℝ) : Prop :=
  ∀ u : ℝ, 0 < μ {z | u ≤ T z}

noncomputable def forwardCap (q ρ : ℝ) : ℝ := if q = 0 then min 1 ρ else 1

noncomputable def info (L : ℕ) (e : ℝ) : ℝ := L * e^2

def Geometry (L N : ℕ → ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∀ n, 0 < L n ∧ 0 < N n) ∧ Tendsto L atTop atTop ∧
    Tendsto (fun n => (N n : ℝ) / L n) atTop (𝓝 ρ)





open Filter MeasureTheory
open scoped BigOperators Topology

theorem lattice_normalization (q ρ : ℝ) (hq : Allowed q) {L N : ℕ → ℕ}
    (geo : Geometry L N ρ) :
    0 < K q ρ ∧
    Tendsto (fun n => KLattice q (N n) (L n)) atTop (𝓝 (K q ρ)) ∧
    Tendsto (fun n => lengthRatio q (N n) (L n)) atTop
      (𝓝 ((1-q) * a q ^ 2 * Real.exp (1-a q) * K q ρ)) := by
  sorry

theorem finite_scores {A : Type} [Fintype A] (E : Emissions A) {q ρ τ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (ht : 0 ≤ τ)
    (cross : Tendsto (fun n => info (L n) (e n)) atTop (𝓝 τ))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    jointLimit E L (fun n w =>
      (forward E q (e n) (N n) w, viterbi E q (e n) (N n) w - offset q (N n) (L n)))
      μ (fun z => (limitForward q ρ τ z, limitViterbi q ρ τ z)) := by
  sorry

theorem crossover_tails {q ρ τ : ℝ} (hq : Allowed q) (hρ : 0 < ρ) (ht : 0 < τ)
    (μ : Measure Path) (brownian : standardBrownian μ) :
    positiveTail μ (limitForward q ρ τ) ∧
    positiveTail μ (limitViterbi q ρ τ) ∧
    Tendsto (logTail μ (limitForward q ρ τ)) atTop (𝓝 (1 / (2*τ*forwardCap q ρ))) ∧
    Tendsto (logTail μ (limitViterbi q ρ τ)) atTop (𝓝 (1 / (2*τ*min 1 ρ))) := by
  sorry

theorem entropy_bounds {A : Type} [Fintype A] (E : Emissions A) {q e : ℝ}
    {N L : ℕ} (hq : Allowed q) (hN : 0 < N) (hL : 0 < L) (he : Admissible E e) :
    kl (altMass E q e N : Word A L → ℝ) (nullMass E) ≤ L * Real.log (1+e^2) ∧
    kl (nullMass E : Word A L → ℝ) (altMass E q e N) ≤ L * matchReverseKL E e := by
  sorry

theorem small_scores {A : Type} [Fintype A] (E : Emissions A) {q ρ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (epos : ∀ n, 0 < e n)
    (small : Tendsto (fun n => info (L n) (e n)) atTop (𝓝 0))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    jointLimit E L (fun n w =>
      (forward E q (e n) (N n) w / Real.sqrt (info (L n) (e n)),
        (viterbi E q (e n) (N n) w - offset q (N n) (L n) +
          min (N n) (L n) * Real.log (p q (L n))) / Real.sqrt (info (L n) (e n))))
      μ (fun z => (linearForward q ρ z, longest ρ z)) := by
  sorry

theorem small_limit_distributions {q ρ : ℝ} (hq : Allowed q) (hρ : 0 < ρ)
    (μ : Measure Path) (brownian : standardBrownian μ) :
    0 < variance q ρ ∧
    (∀ t : ℝ, (∫ z : Path, Complex.exp (Complex.I * ((t * linearForward q ρ z) : ℂ)) ∂μ)
        = (Real.exp (-(t^2) * variance q ρ / 2) : ℂ)) ∧
    (1 ≤ ρ → ∀ z : Path, longest ρ z = z 1 - z 0) ∧
    positiveTail μ (longest ρ) ∧
    Tendsto (logTail μ (longest ρ)) atTop (𝓝 (1 / (2*min 1 ρ))) := by
  sorry

theorem critical_information {A : Type} [Fintype A] (E : Emissions A) {q ρ τ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (ht : 0 < τ)
    (cross : Tendsto (fun n => info (L n) (e n)) atTop (𝓝 τ))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    let f := limitForward q ρ τ
    let forwardKL := ∫ z : Path, Real.exp (f z) * f z ∂μ
    let reverseKL := -(∫ z : Path, f z ∂μ)
    0 < forwardKL ∧ 0 < reverseKL ∧
    Tendsto (fun n => kl (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop (𝓝 forwardKL) ∧
    Tendsto (fun n => kl (nullMass E : Word A (L n) → ℝ) (altMass E q (e n) (N n)))
      atTop (𝓝 reverseKL) := by
  sorry

theorem information_separation {A : Type} [Fintype A] (E : Emissions A) {q ρ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (weak : Tendsto e atTop (𝓝 0))
    (large : Tendsto (fun n => info (L n) (e n)) atTop atTop) :
    Tendsto (fun n => tv (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop (𝓝 1) ∧
    Tendsto (fun n => kl (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop atTop ∧
    Tendsto (fun n => kl (nullMass E : Word A (L n) → ℝ) (altMass E q (e n) (N n)))
      atTop atTop := by
  sorry

theorem vanishing_information_iff {A : Type} [Fintype A] (E : Emissions A) {q ρ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (weak : Tendsto e atTop (𝓝 0))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    let small := Tendsto (fun n => info (L n) (e n)) atTop (𝓝 0)
    (Tendsto (fun n => kl (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop (𝓝 0) ↔ small) ∧
    (Tendsto (fun n => kl (nullMass E : Word A (L n) → ℝ) (altMass E q (e n) (N n)))
      atTop (𝓝 0) ↔ small) := by
  sorry

end WeakLocalOddsChallenge
