module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GlobalGlocalOdds

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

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

noncomputable def nullLengthMass (L : ℕ) : ℝ :=
  let r : ℝ := L / (L + 1)
  (1 - r) * r^L

noncomputable def placementLengthMass (n L : ℕ) : ℝ :=
  let p : ℝ := L / (L + 2)
  (1 - p)^2 * p^(L - coreLength n)

noncomputable def rawOffset (n L : ℕ) : ℝ :=
  Real.log ((placementCount n L : ℝ) * placementLengthMass n L / nullLengthMass L)

noncomputable def rawProfileOdds {L : ℕ} (mode : ScoreMode) (n : ℕ) (w : Word L) : ℝ :=
  let placements := Finset.range (placementCount n L)
  let γ := placementLengthMass n L / nullLengthMass L
  match mode with
  | .forward => γ * ∑ i ∈ placements, ∑ χ : Fin n → Bool, pathOdds w i χ
  | .viterbi =>
    γ * finiteMax placements (fun i => finiteMax Finset.univ (fun χ : Fin n → Bool =>
      pathOdds w i χ))

noncomputable def nullProb {L : ℕ} (event : Word L → Prop) : ℝ := by
  classical
  exact ∑ w : Word L, if event w then (∏ i : Fin L, background (w i)) else 0

noncomputable def increment (mode : ScoreMode) (x : Letter) : ℝ :=
  Real.log (letterOdds mode x)

noncomputable def nullMean (m : ScoreMode) : ℝ :=
  ∑ a : Letter, background a * increment m a

noncomputable def nullVariance (m : ScoreMode) : ℝ :=
  ∑ a : Letter, background a * (increment m a - nullMean m)^2

noncomputable def nullPMF : PMF Letter :=
  PMF.ofFintype (fun a => ENNReal.ofReal (background a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · norm_num [Fin.sum_univ_succ, background]
    · intro a _
      fin_cases a <;> norm_num [background])

noncomputable def nullStream : Measure (ℕ → Letter) :=
  Measure.infinitePi fun _ => nullPMF.toMeasure

noncomputable instance : IsProbabilityMeasure nullStream := by
  unfold nullStream
  infer_instance

def prefixWord (L : ℕ) (stream : ℕ → Letter) : Word L :=
  fun a => stream a.val

noncomputable def standardizedGlobal (m : ScoreMode) (n : ℕ) (stream : ℕ → Letter) : ℝ :=
  ((Real.sqrt (n : ℝ))⁻¹) *
    ((globalScore m n (prefixWord (coreLength n) stream) - n * nullMean m) /
      Real.sqrt (nullVariance m))

noncomputable def tiltedMass (mode : ScoreMode) (t : ℝ) : ℝ :=
  ∑ a : Letter, background a * Real.exp (t * increment mode a)

noncomputable def cumulant (mode : ScoreMode) (t : ℝ) : ℝ :=
  Real.log (tiltedMass mode t)

noncomputable def tiltedMean (mode : ScoreMode) (t : ℝ) : ℝ :=
  (∑ a : Letter, background a * Real.exp (t * increment mode a) * increment mode a) /
    tiltedMass mode t

noncomputable def rate (mode : ScoreMode) (a : ℝ) : ℝ :=
  sSup (Set.range fun s : ℝ => s * a - cumulant mode s)

end GlobalGlocalOdds
