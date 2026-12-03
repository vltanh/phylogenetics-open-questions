module

public import Mathlib

public section

namespace ProfileWeights

open scoped BigOperators

variable {A I R P O : Type*}

noncomputable def aiccPenalty (n d : ℝ) : ℝ :=
  2 * d + 2 * d * (d + 1) / (n - d - 1)

noncomputable def aicc (n d value : ℝ) : ℝ :=
  -2 * value + aiccPenalty n d

noncomputable def bic (n d value : ℝ) : ℝ :=
  -2 * value + d * Real.log n

noncomputable def lrGain (fixed free : ℝ) : ℝ :=
  2 * (free - fixed)

abbrev Weight (I : Type*) := I → ℝ

def Simplex [Fintype I] (w : Weight I) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

abbrev Profiles (I A : Type*) := I → A → ℝ

abbrev StatePair (A : Type*) [LT A] :=
  {ab : A × A // ab.1 < ab.2}

noncomputable def equalInput [DecidableEq A] (π : A → ℝ) (s : ℝ) :
    Matrix A A ℝ :=
  fun a b => s * (if a = b then 1 else 0) + (1 - s) * π b

noncomputable def pairJoint [Fintype I] [Fintype R] [DecidableEq A]
    (π : Profiles I A) (w : Weight I) (rateMass survival : R → ℝ) :
    Matrix A A ℝ :=
  fun a b => ∑ i, w i * (∑ j, rateMass j * π i a * equalInput (π i) (survival j) a b)

noncomputable def refresh [Fintype R] (rateMass survival : R → ℝ) : ℝ :=
  ∑ j, rateMass j * (1 - survival j)

noncomputable def productMatrix [LT A] (π : Profiles I A) :
    Matrix (StatePair A) I ℝ :=
  fun pair i => π i pair.val.1 * π i pair.val.2

noncomputable def offDiagonal [LT A] (J : Matrix A A ℝ) (pair : StatePair A) : ℝ :=
  J pair.val.1 pair.val.2 + J pair.val.2 pair.val.1

noncomputable def normalizeMass [Fintype I] (v : Weight I) : Weight I :=
  fun i => v i / ∑ j, v j

noncomputable def stateMass [Fintype I] [LT A] (π : Profiles I A) (w : Weight I) :
    StatePair A → ℝ :=
  (productMatrix π).mulVec w

noncomputable def categoryMass (p : ℝ) (ρ : O → ℝ) : Option O → ℝ
  | none => 1 - p
  | some o => p * ρ o

noncomputable def observedMismatch [Fintype P] (sites : P → Option O) : Finset P := by
  classical
  exact Finset.univ.filter (fun i => (sites i).isSome = true)

noncomputable def upperTail [Fintype O] (ρ : O → ℝ) (score : O → ℝ) (x : O) :
    ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y => score x ≤ score y), ρ y

noncomputable def mixProfiles [Fintype I] (profile : Profiles I A) (w : Weight I) : A → ℝ :=
  fun a => ∑ i, w i * profile i a

noncomputable def atNull [Fintype I] (profile : Profiles I A) (q₀ : A → ℝ)
    (coeff : Weight I) : A → ℝ :=
  fun a => ∑ i, coeff i * (profile i a - q₀ a)

noncomputable def aggregate [Fintype I] [DecidableEq P] (group : I → P)
    (v : Weight I) : Weight P :=
  fun p => ∑ i, if group i = p then v i else 0

noncomputable def boundaryPower [Fintype I] (w beta : Weight I) : ℝ := by
  classical
  exact ((∑ i : I, if 0 < w i then 1 else beta i) - 1) / 2

noncomputable def bicCenter (d : ℝ) (n : ℕ) (signal : ℕ → ℝ) : ℝ :=
  (signal n - d * Real.log n) / (2 * Real.sqrt (signal n))

noncomputable def centeredGain (n : ℕ) (D signal : ℕ → ℝ) : ℝ :=
  (D n - signal n) / (2 * Real.sqrt (signal n))

end ProfileWeights

namespace ProfileWeightsChallenge

open ProfileWeights Filter
open scoped BigOperators Topology

variable {A I R P O : Type*}

theorem criterion_thresholds (n d fixed free : ℝ) (h : d + 1 < n) :
    (aicc n d free < aicc n 0 fixed ↔ lrGain fixed free > 2 * d * n / (n - d - 1)) ∧
    (bic n d free < bic n 0 fixed ↔ lrGain fixed free > d * Real.log n) := by
  sorry

theorem full_count_aicc (n p d : ℝ) (h : p + d + 1 < n) (hd : 0 ≤ d) :
    aiccPenalty n (p + d) - aiccPenalty n p =
      2 * d * n * (n - 1) / ((n - p - 1) * (n - p - d - 1)) := by
  sorry

theorem path_composition [Fintype A] [DecidableEq A]
    (π : A → ℝ) (s t : ℝ) (hπ : ∑ a, π a = 1) :
    equalInput π s * equalInput π t = equalInput π (s * t) := by
  sorry

theorem pair_law [Fintype I] [Fintype R] [LinearOrder A]
    (π : Profiles I A) (w : Weight I) (rateMass survival : R → ℝ)
    (pair : StatePair A) :
    offDiagonal (pairJoint π w rateMass survival) pair =
      2 * refresh rateMass survival * stateMass π w pair := by
  sorry

theorem conditioned_pair_law [Fintype A] [Fintype I] [Fintype R] [LinearOrder A]
    (π : Profiles I A) (w : Weight I) (rateMass survival : R → ℝ)
    (hc : 0 < refresh rateMass survival) (hm : 0 < ∑ ab, stateMass π w ab) :
    normalizeMass (offDiagonal (pairJoint π w rateMass survival)) =
      normalizeMass (stateMass π w) := by
  sorry

theorem weight_identification [Fintype I] [LT A]
    (π : Profiles I A) (w w' : Weight I) (c c' : ℝ)
    (hw : Simplex w) (hw' : Simplex w') (hc : 0 < c) (hc' : 0 < c')
    (hM : Function.Injective (stateMass π))
    (hEq : ∀ ab, c * stateMass π w ab = c' * stateMass π w' ab) :
    w = w' ∧ c = c' := by
  sorry

theorem mismatch_pattern_factor [Fintype P]
    (p : ℝ) (ρ : O → ℝ) (sites : P → Option O) :
    let U := observedMismatch sites
    (∏ i, categoryMass p ρ (sites i)) =
      (1 - p) ^ (Fintype.card P - U.card) * p ^ U.card *
        ∏ i, ((sites i).map ρ).getD 1 := by
  sorry

theorem conditional_test_size [Fintype O] (ρ score : O → ℝ)
    (hρ : Simplex ρ) (level : ℝ) (hl : 0 ≤ level) :
    (by
      classical
      exact ∑ x ∈ Finset.univ.filter (fun x => upperTail ρ score x ≤ level), ρ x) ≤ level := by
  sorry

theorem fixed_nuisance_cone [Fintype I]
    (π : Profiles I A) (w₀ : Weight I) (hw₀ : Simplex w₀) (v : A → ℝ) :
    (∃ coeff : Weight I, (∀ i, 0 ≤ coeff i) ∧ v = atNull π (mixProfiles π w₀) coeff) ↔
      ∃ (t : ℝ) (w : Weight I), 0 < t ∧ Simplex w ∧
        v = fun a => t * (mixProfiles π w a - mixProfiles π w₀ a) := by
  sorry

theorem merge_identical_profiles [Fintype I] [Fintype P] [DecidableEq P]
    (π : Profiles P A) (group : I → P) (w : Weight I) :
    mixProfiles (π ∘ group) w = mixProfiles π (aggregate group w) := by
  sorry

theorem uniform_prior_power [Fintype I] (w : Weight I) :
    boundaryPower w (fun _ => 1) = ((Fintype.card I : ℝ) - 1) / 2 := by
  sorry

theorem bic_window (D signal : ℕ → ℝ) (d z b : ℝ)
    (hSig : ∀ᶠ n in atTop, 0 < signal n)
    (hD : Tendsto (fun n => centeredGain n D signal) atTop (𝓝 z))
    (hB : Tendsto (fun n => bicCenter d n signal) atTop (𝓝 b)) :
    Tendsto (fun n => (D n - d * Real.log n) / (2 * Real.sqrt (signal n)))
      atTop (𝓝 (z + b)) := by
  sorry

end ProfileWeightsChallenge
