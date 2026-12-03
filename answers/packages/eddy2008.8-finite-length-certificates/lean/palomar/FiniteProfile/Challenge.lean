import Mathlib

open scoped BigOperators
open Filter MeasureTheory

namespace FiniteProfileChallenge

abbrev Alphabet (a : ℕ) := Fin (a + 1)
abbrev State (d : ℕ) := Fin (d + 1)
abbrev Word (a n : ℕ) := Fin n → Alphabet a
abbrev Vector (d : ℕ) := State d → ℚ

inductive Mode
  | forward
  | viterbi
  deriving DecidableEq

noncomputable def aggregate {ι : Type} [Fintype ι] [Nonempty ι]
    (m : Mode) (f : ι → ℚ) : ℚ :=
  match m with
  | .forward => ∑ i, f i
  | .viterbi => Finset.univ.sup' Finset.univ_nonempty f

structure Model (a d : ℕ) where
  initial : Vector d
  terminal : Vector d
  letter : Alphabet a → State d → State d → ℚ
  initial_nonnegative : ∀ i, 0 ≤ initial i
  terminal_nonnegative : ∀ i, 0 ≤ terminal i
  letter_nonnegative : ∀ c i j, 0 ≤ letter c i j

noncomputable def update {d : ℕ} (m : Mode) (A : State d → State d → ℚ)
    (x : Vector d) : Vector d :=
  fun j => aggregate m (fun i => x i * A i j)

noncomputable def terminalScore {a d : ℕ} (H : Model a d) (m : Mode)
    (x : Vector d) : ℚ :=
  aggregate m (fun i => x i * H.terminal i)

noncomputable def stateAfter {a d : ℕ} (H : Model a d) (m : Mode)
    (w : List (Alphabet a)) : Vector d :=
  w.foldl (fun x c => update m (H.letter c) x) H.initial

noncomputable def score {a d : ℕ} (H : Model a d) (m : Mode)
    (w : List (Alphabet a)) : ℚ :=
  terminalScore H m (stateAfter H m w)

def nullMass {a : ℕ} (R : Alphabet a → ℚ) (w : List (Alphabet a)) : ℚ :=
  (w.map R).prod

noncomputable def tail {a n : ℕ} (R : Alphabet a → ℚ)
    (z : List (Alphabet a) → ℚ) (t : ℚ) : ℚ :=
  ∑ w : Word a n, if t ≤ z (List.ofFn w) then nullMass R (List.ofFn w) else 0

noncomputable def ceiling {a n : ℕ} (z : List (Alphabet a) → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : Word a n => z (List.ofFn w))

noncomputable def maxMatrix {a d : ℕ} (H : Model a d) (i j : State d) : ℚ :=
  aggregate .viterbi (fun c => H.letter c i j)

noncomputable def suffixBound {a d : ℕ} (H : Model a d) (m : Mode)
    (upper : Bool) : ℕ → Vector d
  | 0 => H.terminal
  | h + 1 => fun i =>
    let values := fun c : Alphabet a =>
      aggregate m (fun j => H.letter c i j * suffixBound H m upper h j)
    if upper then aggregate .viterbi values else -aggregate .viterbi (fun c => -values c)

structure GeometricRounding (g : ℚ) where
  down : ℚ → ℚ
  zero : down 0 = 0
  exponent : ∀ x, 0 < x → ∃ k : ℤ, down x = g ^ k
  lower : ∀ x, 0 ≤ x → x / g ≤ down x
  upper : ∀ x, 0 ≤ x → down x ≤ x

noncomputable def roundedState {a d : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (G : GeometricRounding g) (w : List (Alphabet a)) : Vector d :=
  w.foldl (fun x c j => G.down (update m (H.letter c) x j)) H.initial

noncomputable def roundedScore {a d : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (G : GeometricRounding g) (w : List (Alphabet a)) : ℚ :=
  terminalScore H m (roundedState H m G w)

noncomputable def roundedMass {a d n : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (G : GeometricRounding g) (R : Alphabet a → ℚ) (x : Vector d) : ℚ :=
  ∑ w : Word a n, if roundedState H m G (List.ofFn w) = x
    then nullMass R (List.ofFn w) else 0

def twoMatchOdds (δ : ℚ) (a : Bool) : ℚ := if a then 1 + δ else 1 - δ

def twoMatchPaths (δ : ℚ) (a b : Bool) : List ℚ :=
  let x := twoMatchOdds δ a
  let y := twoMatchOdds δ b
  [9 / 32 * x, 9 / 32 * x, 9 / 32 * y, 9 / 32 * y, 9 / 64 * x * y]

def twoMatchScore (m : Mode) (δ : ℚ) (a b : Bool) : ℚ :=
  let paths := twoMatchPaths δ a b
  match m with
  | .forward => paths.sum
  | .viterbi => paths.foldl max 0

structure Core (a N : ℕ) where
  null : Alphabet a → ℝ
  emissions : Fin N → Alphabet a → ℝ
  path : ℕ → List (Option (Fin N))
  mass : ℕ → ℝ
  shortened : Finset ℕ
  holdBound : ℝ
  null_positive : ∀ c, 0 < null c
  null_total : ∑ c, null c = 1
  emission_nonnegative : ∀ i c, 0 ≤ emissions i c
  emission_total : ∀ i, ∑ c, emissions i c = 1
  mass_nonnegative : ∀ h, 0 ≤ mass h
  mass_total : HasSum mass 1
  length_positive : ∀ h, 0 < (path h).length
  ordered_matches : ∀ h, ((path h).filterMap id).Nodup
  shortened_nonempty : shortened.Nonempty
  hold_nonnegative : 0 ≤ holdBound
  hold_lt_one : holdBound < 1
  remove_loops : ∀ h, ∃ k ∈ shortened,
    (path k).length ≤ (path h).length ∧
    (path k).filterMap id = (path h).filterMap id ∧
    mass h ≤ mass k * holdBound ^ ((path h).length - (path k).length)

def lengthP (L : ℕ) : ℝ := (L : ℝ) / (L + 2)
def lengthR (L : ℕ) : ℝ := (L : ℝ) / (L + 1)

noncomputable def flankFactor (L : ℕ) : ℝ :=
  let p := lengthP L
  let r := lengthR L
  (1 - p)^2 * p^L / ((1 - r) * r^L)

noncomputable def expectedLengthRatio {a N : ℕ} (C : Core a N) (L : ℕ) : ℝ :=
  flankFactor L * ∑' h : ℕ, if (C.path h).length ≤ L then
    C.mass h * (L - (C.path h).length + 1 : ℕ) / (lengthP L)^(C.path h).length
    else 0

noncomputable def windowOdds {a N : ℕ} (C : Core a N) (X : ℕ → Alphabet a)
    (h j : ℕ) : ℝ :=
  ∏ i : Fin (C.path h).length, match (C.path h).get i with
    | none => 1
    | some k => C.emissions k (X (j + i.val)) / C.null (X (j + i.val))

noncomputable def rawForward {a N : ℕ} (C : Core a N) (X : ℕ → Alphabet a)
    (L : ℕ) : ℝ :=
  flankFactor L * ∑' h : ℕ, if (C.path h).length ≤ L then
    C.mass h / (lengthP L)^(C.path h).length *
      ∑ j ∈ Finset.range (L - (C.path h).length + 1), windowOdds C X h j
    else 0

noncomputable def rawViterbi {a N : ℕ} (C : Core a N) (X : ℕ → Alphabet a)
    (L : ℕ) : ℝ :=
  flankFactor L * ⨆ pair : ℕ × ℕ,
    if pair.2 + (C.path pair.1).length ≤ L then
      C.mass pair.1 / (lengthP L)^(C.path pair.1).length *
        windowOdds C X pair.1 pair.2
    else 0

noncomputable def bestPathOdds {a N : ℕ} (C : Core a N) (h : ℕ) : ℝ :=
  C.mass h * ∏ i ∈ ((C.path h).filterMap id).toFinset,
    Finset.univ.sup' Finset.univ_nonempty (fun c => C.emissions i c / C.null c)

noncomputable def fixedCeiling {a N : ℕ} (C : Core a N) : ℝ :=
  C.shortened.sup' C.shortened_nonempty (bestPathOdds C)

def IIDPrefixLaw {a : ℕ} (μ : Measure (ℕ → Alphabet a))
    (R : Alphabet a → ℝ) : Prop :=
  ∀ {L : ℕ} (w : Word a L),
    μ {X | ∀ i : Fin L, X i.val = w i} = ENNReal.ofReal (∏ i, R (w i))


theorem viterbi_ceiling {a d L : ℕ} (H : Model a d) :
    ceiling (n := L) (score H .viterbi) =
      terminalScore H .viterbi
        (Nat.iterate (update .viterbi (maxMatrix H)) L H.initial) := by
  sorry

theorem prefix_bounds {a d : ℕ} (H : Model a d) (m : Mode)
    (w s : List (Alphabet a)) :
    aggregate m (fun i => stateAfter H m w i * suffixBound H m false s.length i)
      ≤ score H m (w ++ s) ∧
    score H m (w ++ s) ≤
      aggregate m (fun i => stateAfter H m w i * suffixBound H m true s.length i) := by
  sorry

theorem rounded_certificates {a d L : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (hg : 1 < g) (G : GeometricRounding g)
    (R : Alphabet a → ℚ) (hR : ∀ c, 0 ≤ R c) (t : ℚ) :
    (∀ w : Word a L,
      score H m (List.ofFn w) / g ^ L ≤ roundedScore H m G (List.ofFn w) ∧
      roundedScore H m G (List.ofFn w) ≤ score H m (List.ofFn w)) ∧
    (tail (n := L) R (roundedScore H m G) t ≤ tail (n := L) R (score H m) t ∧
      tail (n := L) R (score H m) t ≤ tail (n := L) R (roundedScore H m G) (t / g ^ L)) ∧
    (ceiling (n := L) (roundedScore H m G) ≤ ceiling (n := L) (score H m) ∧
      ceiling (n := L) (score H m) ≤ g ^ L * ceiling (n := L) (roundedScore H m G)) := by
  sorry

theorem rounded_state_update {a d n : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (G : GeometricRounding g) (R : Alphabet a → ℚ) (v : Vector d) :
    roundedMass (n := n + 1) H m G R v =
      ∑ x ∈ (Finset.univ : Finset (Word a n)).image
          (fun w => roundedState H m G (List.ofFn w)),
        ∑ c : Alphabet a,
          if (fun j => G.down (update m (H.letter c) x j)) = v
          then roundedMass (n := n) H m G R x * R c else 0 := by
  sorry

theorem low_information_bound {n L k : ℕ} (m : Mode) (δ : ℚ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (w : Fin (k + 1) → ℚ) (hw : ∀ j, 0 ≤ w j)
    (informative : Fin (k + 1) → Finset (Fin L))
    (hsize : ∀ j, (informative j).card ≤ n)
    (u : Fin (k + 1) → Fin L → ℚ)
    (hin : ∀ j i, i ∈ informative j → 1 - δ ≤ u j i ∧ u j i ≤ 1 + δ)
    (hout : ∀ j i, i ∉ informative j → u j i = 1) :
    (1 - δ) ^ min n L * aggregate m w ≤
      aggregate m (fun j => w j * ∏ i, u j i) ∧
    aggregate m (fun j => w j * ∏ i, u j i) ≤
      (1 + δ) ^ min n L * aggregate m w := by
  sorry

theorem two_match_example (δ : ℚ) (hp : 0 < δ) (hq : δ < 1) :
    (∀ a b, twoMatchScore .viterbi δ a b =
      9 / 32 * max (twoMatchOdds δ a) (twoMatchOdds δ b)) ∧
    (∀ a b, twoMatchScore .forward δ a b =
      9 / 16 * ((1 / 4) * twoMatchOdds δ a * twoMatchOdds δ b +
        twoMatchOdds δ a + twoMatchOdds δ b)) ∧
    (9 / 64 * (1 + δ)^2 < twoMatchScore .viterbi δ true true) ∧
    ((Finset.univ.filter (fun w : Bool × Bool =>
      twoMatchScore .viterbi δ w.1 w.2 = twoMatchScore .viterbi δ true true)).card = 3) ∧
    ((Finset.univ.filter (fun w : Bool × Bool =>
      twoMatchScore .forward δ w.1 w.2 = twoMatchScore .forward δ true true)).card = 1) := by
  sorry

theorem fixed_core_limits {a N : ℕ} (C : Core a N)
    (μ : Measure (ℕ → Alphabet a)) [IsProbabilityMeasure μ]
    (hiid : IIDPrefixLaw μ C.null) :
    ∀ᵐ X ∂μ,
      Tendsto (rawForward C X) atTop (𝓝 (4 / Real.exp 1)) ∧
      Tendsto (fun L : ℕ => L * rawViterbi C X L) atTop
        (𝓝 ((4 / Real.exp 1) * fixedCeiling C)) ∧
      Tendsto (fun L => rawForward C X L / expectedLengthRatio C L) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => L * rawViterbi C X L / expectedLengthRatio C L) atTop
        (𝓝 (fixedCeiling C)) := by
  sorry

theorem fixed_core_saturation {a N : ℕ} (C : Core a N)
    (μ : Measure (ℕ → Alphabet a)) [IsProbabilityMeasure μ]
    (hiid : IIDPrefixLaw μ C.null) :
    ∀ᶠ L : ℕ in atTop, ∃ h ∈ C.shortened, ∃ w : Word a (C.path h).length,
      (∀ c ∈ C.shortened, bestPathOdds C c / (lengthP L)^(C.path c).length ≤
        bestPathOdds C h / (lengthP L)^(C.path h).length) ∧
      (C.mass h * windowOdds C
        (fun j => if hj : j < (C.path h).length then w ⟨j, hj⟩ else 0) h 0 =
        bestPathOdds C h) ∧
      ENNReal.ofReal (1 - (1 - ∏ i, C.null (w i)) ^ (L / (C.path h).length)) ≤
        μ {X | rawViterbi C X L =
          flankFactor L * (bestPathOdds C h / (lengthP L)^(C.path h).length)} := by
  sorry

end FiniteProfileChallenge
