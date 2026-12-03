import Mathlib

set_option autoImplicit false

namespace GlobalGlocalOddsChallenge

open MeasureTheory
open scoped BigOperators

abbrev Letter := Fin 3
abbrev Word (L : ℕ) := Fin L → Letter

inductive ScoreMode where
  | forward
  | viterbi

noncomputable def background (a : Letter) : ℝ :=
  if a.val < 2 then 1 / 8 else 3 / 4

noncomputable def emission (route : Bool) (a : Letter) : ℝ :=
  if route then
    if a.val = 0 then 7 / 8 else 1 / 16
  else
    if a.val = 0 then 1 / 8 else if a.val = 1 then 3 / 4 else 1 / 8

noncomputable def pathLetterOdds (route : Bool) (a : Letter) : ℝ :=
  emission route a / (2 * background a)

noncomputable def letterOdds (mode : ScoreMode) (a : Letter) : ℝ :=
  match mode with
  | .forward => pathLetterOdds true a + pathLetterOdds false a
  | .viterbi => max (pathLetterOdds true a) (pathLetterOdds false a)

def coreLength (n : ℕ) : ℕ := 2 * n + 1

def placementCount (n L : ℕ) : ℕ := L + 1 - coreLength n

def wordAt {L : ℕ} (w : Word L) (i : ℕ) : Letter :=
  if h : i < L then w ⟨i, h⟩ else 0

noncomputable def finiteMax {A : Type} (s : Finset A) (f : A → ℝ) : ℝ := by
  classical
  exact if h : s.Nonempty then s.sup' h f else 0

noncomputable def pathOdds {n L : ℕ} (w : Word L) (start : ℕ)
    (choices : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, pathLetterOdds (choices j) (wordAt w (start + 2*j.val + 1))

noncomputable def windowScore {L : ℕ} (mode : ScoreMode) (n start : ℕ) (w : Word L) : ℝ :=
  ∑ j : Fin n, Real.log (letterOdds mode (wordAt w (start + 2*j.val + 1)))

noncomputable def globalScore (mode : ScoreMode) (n : ℕ) (w : Word (coreLength n)) : ℝ :=
  windowScore mode n 0 w

noncomputable def glocalScore {L : ℕ} (mode : ScoreMode) (n : ℕ) (w : Word L) : ℝ :=
  let M := placementCount n L
  match mode with
  | .forward =>
    Real.log ((∑ i ∈ Finset.range M, Real.exp (windowScore .forward n i w)) / M)
  | .viterbi =>
    finiteMax (Finset.range M) (fun i => windowScore .viterbi n i w) - Real.log (M : ℝ)

noncomputable def oddsFromPaths {L : ℕ} (mode : ScoreMode) (n : ℕ) (w : Word L) : ℝ :=
  let M := placementCount n L
  match mode with
  | .forward =>
    (∑ i ∈ Finset.range M, ∑ χ : Fin n → Bool, pathOdds w i χ) / M
  | .viterbi =>
    finiteMax (Finset.range M) (fun i => finiteMax Finset.univ (fun χ : Fin n → Bool =>
      pathOdds w i χ)) / M

noncomputable def rawOffset (n L : ℕ) : ℝ :=
  let p : ℝ := L / (L + 2)
  let r : ℝ := L / (L + 1)
  Real.log ((placementCount n L : ℝ) * (1-p)^2 * p^(L-coreLength n) /
    ((1-r) * r^L))

noncomputable def nullProb {L : ℕ} (event : Word L → Prop) : ℝ := by
  classical
  exact ∑ w : Word L, if event w then (∏ i : Fin L, background (w i)) else 0

def prefixWord (L : ℕ) (stream : ℕ → Letter) : Word L :=
  fun i => stream i.val

def backgroundStream (law : Measure (ℕ → Letter)) : Prop :=
  law Set.univ = 1 ∧ ∀ (L : ℕ) (w : Word L),
    (law {stream | prefixWord L stream = w}).toReal =
      ∏ i : Fin L, background (w i)

noncomputable def increment (mode : ScoreMode) (x : Letter) : ℝ :=
  Real.log (letterOdds mode x)

noncomputable def tiltedMass (mode : ScoreMode) (t : ℝ) : ℝ :=
  ∑ a : Letter, background a * Real.exp (t * increment mode a)

noncomputable def cumulant (mode : ScoreMode) (t : ℝ) : ℝ :=
  Real.log (tiltedMass mode t)

noncomputable def tiltedMean (mode : ScoreMode) (t : ℝ) : ℝ :=
  (∑ a : Letter, background a * Real.exp (t * increment mode a) * increment mode a) /
    tiltedMass mode t

noncomputable def nullMean (mode : ScoreMode) : ℝ :=
  ∑ a : Letter, background a * increment mode a

noncomputable def nullSD (mode : ScoreMode) : ℝ :=
  Real.sqrt (∑ a : Letter, background a * (increment mode a - nullMean mode)^2)

noncomputable def rate (mode : ScoreMode) (a : ℝ) : ℝ :=
  sSup (Set.range fun s : ℝ => s * a - cumulant mode s)

noncomputable def feasibleRates (mode : ScoreMode) (c : ℝ) : Set ℝ :=
  {a | increment mode 2 ≤ a ∧ a ≤ increment mode 0 ∧ rate mode a ≤ c}

noncomputable def highLimit (mode : ScoreMode) (c : ℝ) : ℝ :=
  match mode with
  | .forward => sSup ((fun a : ℝ => a - rate .forward a) '' feasibleRates .forward c)
  | .viterbi => sSup (feasibleRates .viterbi c) - c

noncomputable def normalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, Real.exp (-(t^2) / 2) / Real.sqrt (2 * Real.pi)

abbrev BrownianPair := C(ℝ, ℝ) × C(ℝ, ℝ)

def standardBrownianPair (law : Measure BrownianPair) : Prop :=
  law Set.univ = 1 ∧
    ∀ (N : ℕ) (times weights₁ weights₂ : Fin N → ℝ), (∀ i, 0 ≤ times i) →
      (∫ b : BrownianPair, Complex.exp (Complex.I *
        ((∑ i : Fin N, weights₁ i * b.1 (times i) + weights₂ i * b.2 (times i) : ℝ) : ℂ))
          ∂law) =
      ((Real.exp (-(∑ i : Fin N, ∑ j : Fin N,
          (weights₁ i * weights₁ j + weights₂ i * weights₂ j) * min (times i) (times j)) / 2) : ℝ) : ℂ)

noncomputable def scan (ρ : ℝ) (paths : BrownianPair) : ℝ :=
  let interval := Set.Icc (0 : ℝ) (ρ - 1)
  max (sSup ((fun t : ℝ => paths.1 (t + 1) - paths.1 t) '' interval))
    (sSup ((fun t : ℝ => paths.2 (t + 1) - paths.2 t) '' interval))

noncomputable def scanCDF (law : Measure BrownianPair) (ρ x : ℝ) : ℝ :=
  (law {b | scan ρ b ≤ x}).toReal

noncomputable def adjustedScore {L : ℕ} (mode : ScoreMode) (n : ℕ) (w : Word L) : ℝ :=
  match mode with
  | .forward => glocalScore .forward n w
  | .viterbi => glocalScore .viterbi n w + Real.log (placementCount n L : ℝ)


open Filter MeasureTheory
open scoped BigOperators

theorem finite_path_factorization {L : ℕ} (mode : ScoreMode) (n : ℕ)
    (hL : coreLength n ≤ L) (w : Word L) :
    Real.exp (glocalScore mode n w) = oddsFromPaths mode n w := by
  sorry

theorem global_normal_limit (mode : ScoreMode) (x : ℝ) :
    Tendsto (fun n => nullProb (fun w : Word (coreLength n) =>
      globalScore mode n w ≤ (n : ℝ) * nullMean mode +
        nullSD mode * Real.sqrt (n : ℝ) * x))
      atTop (𝓝 (normalCDF x)) := by
  sorry

theorem fixed_core_collapse (n : ℕ) (law : Measure (ℕ → Letter))
    (hlaw : backgroundStream law) :
    ∀ᵐ stream ∂law,
      Tendsto (fun L => glocalScore .forward n (prefixWord L stream)) atTop (𝓝 0) ∧
      Tendsto (fun L => adjustedScore .viterbi n (prefixWord L stream))
        atTop (𝓝 ((n : ℝ) * increment .viterbi 0)) := by
  sorry

theorem glocal_scan_limit (mode : ScoreMode) (ρ : ℝ) (hρ : 1 < ρ)
    (L : ℕ → ℕ) (hL : ∀ᶠ n in atTop, coreLength n ≤ L n)
    (hratio : Tendsto (fun n => (L n : ℝ) / (2 * (n : ℝ))) atTop (𝓝 ρ))
    (law : Measure BrownianPair) (hlaw : standardBrownianPair law)
    (x : ℝ) (hx : ContinuousAt (scanCDF law ρ) x) :
    Tendsto (fun n => nullProb (fun w : Word (L n) =>
      adjustedScore mode n w ≤ (n : ℝ) * nullMean mode +
        nullSD mode * Real.sqrt (n : ℝ) * x))
      atTop (𝓝 (scanCDF law ρ x)) := by
  sorry

theorem global_tail_shift (mode : ScoreMode) (a s t : ℝ)
    (hs : 0 < s) (ha : tiltedMean mode s = a)
    (hrange : nullMean mode < a ∧ a < increment mode 0) :
    Tendsto (fun n =>
      nullProb (fun w : Word (coreLength n) => a * n + t ≤ globalScore mode n w) /
      nullProb (fun w : Word (coreLength n) => a * n ≤ globalScore mode n w))
      atTop (𝓝 (Real.exp (-s * t))) := by
  sorry

theorem glocal_subexponential_rate (mode : ScoreMode) (a : ℝ)
    (ha : nullMean mode < a ∧ a < increment mode 0)
    (L : ℕ → ℕ) (hL : ∀ᶠ n in atTop, coreLength n ≤ L n)
    (hlog : Tendsto (fun n => Real.log (L n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => -Real.log (nullProb (fun w : Word (L n) =>
      a * n ≤ glocalScore mode n w)) / n) atTop (𝓝 (rate mode a)) := by
  sorry

theorem nonunit_logarithmic_rates (a : ℝ) (ha : 0 < a) :
    (a < increment .forward 0 → a ≤ rate .forward a ∧
      (rate .forward a = a ↔ a = tiltedMean .forward 1)) ∧
    (a < increment .viterbi 0 → a < rate .viterbi a) := by
  sorry

theorem exponential_target_limit (mode : ScoreMode) (c : ℝ) (hc : 0 ≤ c)
    (L : ℕ → ℕ) (hL : ∀ᶠ n in atTop, coreLength n ≤ L n)
    (hlog : Tendsto (fun n => Real.log (L n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => nullProb (fun w : Word (L n) =>
      |glocalScore mode n w / (n : ℝ) - highLimit mode c| > ε))
      atTop (𝓝 0) := by
  sorry

end GlobalGlocalOddsChallenge
