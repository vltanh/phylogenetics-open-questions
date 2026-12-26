import Mathlib

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory

-- BEGIN SHARED DEFINITIONS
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

def witnessParent (left right leftTip rightTip : State) (i : Taxon) : State :=
  if i ∈ leftCherry then leftTip else
  if i ∈ rightCherry then rightTip else
  if i = 2 then left else right

noncomputable def witness (t : ℝ) (x : Pattern) : ℝ :=
  let r := Real.exp (-t)
  (∑ left : State, ∑ right : State, ∑ leftTip : State, ∑ rightTip : State,
    (kernel r left leftTip * kernel (Real.exp (-5 * t)) left right * kernel r right rightTip) *
    ∏ i : Taxon, kernel (witnessPendant i) (witnessParent left right leftTip rightTip i) (x i)) / 4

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
-- END SHARED DEFINITIONS
