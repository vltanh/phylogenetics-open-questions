import Mathlib

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory

namespace StarDecomposition

noncomputable section

abbrev Taxon := Fin 6
abbrev State := Fin 4
abbrev Pattern := Taxon → State
abbrev Law := Pattern → ℝ
abbrev Split := Finset Taxon

def kernel (f : ℝ) (a b : State) : ℝ :=
  (1 + (4 * (if a = b then 1 else 0) - 1) * f) / 4

def pendantSide (a : Taxon → ℝ) (S : Split) (x : Pattern) (y : State) : ℝ :=
  ∏ i ∈ S, kernel (a i) y (x i)

def starLaw (a : Taxon → ℝ) (x : Pattern) : ℝ :=
  (∑ y : State, pendantSide a Finset.univ x y) / 4

def splitLaw (a : Taxon → ℝ) (S : Split) (f : ℝ) (x : Pattern) : ℝ :=
  (∑ y : State, ∑ z : State,
    pendantSide a S x y * kernel f y z * pendantSide a Sᶜ x z) / 4

def positiveLaw (p : Law) : Prop :=
  (∀ x, 0 < p x) ∧ (∑ x, p x) = 1

def validPendants (a : Taxon → ℝ) : Prop :=
  ∀ i, a i ∈ Set.Icc (0 : ℝ) 1

def interiorPendants (a : Taxon → ℝ) : Prop :=
  ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1

def starModel : Set Law :=
  {q | ∃ a, validPendants a ∧ q = starLaw a}

def splitModel (S : Split) : Set Law :=
  {q | ∃ a f, validPendants a ∧ f ∈ Set.Icc (0 : ℝ) 1 ∧ q = splitLaw a S f}

noncomputable def score (model : Set Law) (p : Law) : ℝ :=
  sSup ((fun q : Law => ∑ x, p x * Real.log (q x)) '' {q ∈ model | positiveLaw q})

noncomputable def pendantTangent (a : Taxon → ℝ) (i : Taxon) (x : Pattern) : ℝ :=
  (∑ y : State, (kernel (a i) y (x i) - 1 / 4) *
    pendantSide a (Finset.univ.erase i) x y) / 4

def splitTangent (a : Taxon → ℝ) (S : Split) (x : Pattern) : ℝ :=
  (∑ y : State, pendantSide a S x y) *
    (∑ z : State, pendantSide a Sᶜ x z) / 16 - starLaw a x

def fisher (p u v : Law) : ℝ :=
  ∑ x, u x * v x / p x

noncomputable def removeDirection (p b v : Law) : Law :=
  fun x => v x - fisher p v b / fisher p b b * b x

def removeSpan (p : Law) : ℕ → List Law → Law → Law
  | 0, _, v => v
  | _ + 1, [], v => v
  | n + 1, b :: rest, v =>
    removeSpan p n (rest.map (removeDirection p b)) (removeDirection p b v)

def residual (a : Taxon → ℝ) : Law → Law :=
  removeSpan (starLaw a) 6 (List.ofFn (pendantTangent a))

noncomputable def gain (a : Taxon → ℝ) (S : Split) (d : Law) : ℝ :=
  let b := residual a (splitTangent a S)
  (max 0 (fisher (starLaw a) b (residual a d))) ^ 2 / fisher (starLaw a) b b

def keepsRemainder (curve : ℝ → Law) (p d : Law) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t, 0 < t → t < δ →
    ∀ x, |curve t x - p x - t * d x| ≤ C * t ^ 2

noncomputable def witnessPendant : Taxon → ℝ :=
  ![1/10, 8/10, 7/10, 8/10, 3/10, 9/10]

def leftCherry : Split := {0, 1}
def rightCherry : Split := {4, 5}
def middleSplit : Split := {0, 1, 2}
def wrongCherry : Split := {1, 2}

def trueSplits : Finset Split := {leftCherry, rightCherry, middleSplit}

noncomputable def witness (t : ℝ) (x : Pattern) : ℝ :=
  let r := Real.exp (-t)
  let left (y : State) := (∑ z : State,
    kernel r y z * pendantSide witnessPendant leftCherry x z) *
    kernel (witnessPendant 2) y (x 2)
  let right (y : State) := (∑ z : State,
    kernel r y z * pendantSide witnessPendant rightCherry x z) *
    kernel (witnessPendant 3) y (x 3)
  (∑ y : State, ∑ z : State, left y * kernel (Real.exp (-5 * t)) y z * right z) / 4

noncomputable def witnessDirection : Law :=
  fun x => splitTangent witnessPendant leftCherry x +
    5 * splitTangent witnessPendant middleSplit x +
    splitTangent witnessPendant rightCherry x

noncomputable def otherGains : Set ℝ :=
  {g | ∃ S : Split, S.card = 2 ∧ S ≠ wrongCherry ∧ g = gain witnessPendant S witnessDirection}

def containsSplit (splits : Finset Split) (S : Split) : Prop :=
  S ∈ splits ∨ Sᶜ ∈ splits

def sameSplits (A B : Finset Split) : Prop :=
  ∀ S : Split, containsSplit A S ↔ containsSplit B S

noncomputable def firstStep (p : Law) (S : Split) : Prop :=
  S.card = 2 ∧ score starModel p < score (splitModel S) p ∧
    ∀ T : Split, T.card = 2 → T ≠ S → score (splitModel T) p < score (splitModel S) p

def empirical {Ω : Type*} (X : ℕ → Ω → Pattern) (n : ℕ) (ω : Ω) : Law :=
  fun x => (∑ i ∈ Finset.range n, if X i ω = x then (1 : ℝ) else 0) / n

end

end StarDecomposition

namespace StarDecompositionChallenge

open StarDecomposition

theorem first_refinement_expansion (a : Taxon → ℝ) (S : Split) (curve : ℝ → Law) (d : Law)
    (ha : interiorPendants a) (hS : 2 ≤ S.card) (hSc : 2 ≤ (Sᶜ).card)
    (hzero : curve 0 = starLaw a)
    (hcurve : ∃ η : ℝ, 0 < η ∧ ∀ t, 0 ≤ t → t < η → positiveLaw (curve t))
    (hrem : keepsRemainder curve (starLaw a) d) :
    0 < fisher (starLaw a) (residual a (splitTangent a S)) (residual a (splitTangent a S)) ∧
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t, 0 < t → t < δ →
      |score (splitModel S) (curve t) - score starModel (curve t) -
        t ^ 2 * gain a S d / 2| ≤ C * t ^ 3 := by
  sorry

theorem rational_certificate :
    (318 < gain witnessPendant wrongCherry witnessDirection ∧
      gain witnessPendant wrongCherry witnessDirection < 320) ∧
    (179 < sSup otherGains ∧ sSup otherGains < 180) ∧
    (10 < max (gain witnessPendant leftCherry witnessDirection)
            (gain witnessPendant rightCherry witnessDirection) ∧
      max (gain witnessPendant leftCherry witnessDirection)
            (gain witnessPendant rightCherry witnessDirection) < 11) := by
  sorry

theorem wrong_first_split :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      interiorPendants witnessPendant ∧
      Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 ∧ Real.exp (-5 * t) ∈ Set.Ioo (0 : ℝ) 1 ∧
      positiveLaw (witness t) ∧ ¬containsSplit trueSplits wrongCherry ∧
      firstStep (witness t) wrongCherry ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ q : Law, positiveLaw q →
        (∀ x, |q x - witness t x| < ρ) → firstStep q wrongCherry) := by
  sorry

theorem inconsistent_under_iid :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [MeasurableSpace Pattern] [MeasurableSingletonClass Pattern]
        (X : ℕ → Ω → Pattern) (output : ℕ → Ω → Finset Split),
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ i x, (μ {ω | X i ω = x}).toReal = witness t x) →
        (∀ n ω S, firstStep (empirical X n ω) S → containsSplit (output n ω) S) →
        (∀ n, MeasurableSet {ω | sameSplits (output n ω) trueSplits}) →
        (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, firstStep (empirical X n ω) wrongCherry ∧
          ¬sameSplits (output n ω) trueSplits) ∧
        Tendsto (fun n => (μ {ω | sameSplits (output n ω) trueSplits}).toReal)
          atTop (𝓝 (0 : ℝ)) := by
  sorry

end StarDecompositionChallenge
