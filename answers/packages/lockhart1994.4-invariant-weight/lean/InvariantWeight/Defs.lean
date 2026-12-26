import Mathlib

open scoped BigOperators Matrix

namespace InvariantWeight

noncomputable section

abbrev PairData (X : Type*) := X → X → ℝ

structure Retentions (X : Type*) where
  value : PairData X
  symmetric : ∀ i j, value i j = value j i
  diagonal : ∀ i, value i i = 1
  interior : ∀ i j, i ≠ j → 0 < value i j ∧ value i j < 1

def massDomain {X : Type*} (s : PairData X) (t : ℝ) : Prop :=
  0 ≤ t ∧ t < 1 ∧ ∀ i j, i ≠ j → t < s i j

def unmix (s t : ℝ) : ℝ := (s - t) / (1 - t)

noncomputable def corrected {X : Type*} (s : PairData X) (t : ℝ) : PairData X :=
  fun i j => -Real.log (unmix (s i j) t)

def triangleLine (x y z t : ℝ) : ℝ := z - x * y + t * (x + y - z - 1)

def pairingLine (x y t : ℝ) : ℝ := x * y - t * (x + y)

def leastTwice (a b c : ℝ) : Prop :=
  (a = b ∧ a ≤ c) ∨ (a = c ∧ a ≤ b) ∨ (b = c ∧ b ≤ a)

def affineFits {X : Type*} (s : PairData X) (t : ℝ) : Prop :=
  massDomain s t ∧
  (∀ i j k, [i, j, k].Nodup → 0 ≤ triangleLine (s i j) (s j k) (s i k) t) ∧
  (∀ i j k l, [i, j, k, l].Nodup →
    leastTwice (pairingLine (s i j) (s k l) t) (pairingLine (s i k) (s j l) t)
      (pairingLine (s i l) (s j k) t))

/-- Nonnegative compatible split sums represent weighted unrooted tree metrics. -/
structure SplitWeights (X : Type*) [Fintype X] [DecidableEq X] where
  splits : Finset (Finset X)
  proper : ∀ A ∈ splits, A.Nonempty ∧ A ≠ Finset.univ
  compatible : ∀ A ∈ splits, ∀ B ∈ splits,
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = Finset.univ
  weight : Finset X → ℝ
  nonnegative : ∀ A ∈ splits, 0 ≤ weight A

noncomputable def splitDistance {X : Type*} [Fintype X] [DecidableEq X]
    (T : SplitWeights X) (i j : X) : ℝ :=
  ∑ A ∈ T.splits, if decide (i ∈ A) = decide (j ∈ A) then 0 else T.weight A

def hasTree {X : Type*} [Fintype X] [DecidableEq X] (d : PairData X) : Prop :=
  ∃ T : SplitWeights X, ∀ i j, d i j = splitDistance T i j

def mix (c q : ℝ) : ℝ := c + (1 - c) * q

def pairMatrix {k : ℕ} (π : Fin k → ℝ) (s : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => (if a = b then s * π a else 0) + (1 - s) * π a * π b

def transition {k : ℕ} (π : Fin k → ℝ) (r : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => (if a = b then r else 0) + (1 - r) * π b

def probabilityVector {k : ℕ} (π : Fin k → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1

def twoCompositionPair {k : ℕ} (π ν : Fin k → ℝ) (t q : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => (1 - t) * pairMatrix π q a b + if a = b then t * ν a else 0

def rowDifference {X : Type*} (s : PairData X) (a b i j k : X) : ℝ :=
  (s a i - s a k) * (s b j - s b k) - (s a j - s a k) * (s b i - s b k)

def numerator {X : Type*} (s : PairData X) (a b i j : X) : ℝ :=
  s a i * s b j - s a j * s b i

def slope {X : Type*} (s : PairData X) (a b i j : X) : ℝ :=
  s a i + s b j - s a j - s b i

/-- Sides zero and one are the two cherries. Side two is the center singleton. -/
structure FiveShape where
  side : Fin 5 → Fin 3
  sideSize : ∀ j : Fin 3,
    (Finset.univ.filter (fun i : Fin 5 => side i = j)).card = if j = 2 then 1 else 2

def FiveShape.Cherry (T : FiveShape) (a b : Fin 5) : Prop := a ≠ b ∧ T.side a = T.side b

abbrev Parameters := Fin 8 → ℝ

def inner (θ : Parameters) (side : Fin 3) : ℝ :=
  if side = 0 then θ 5 else if side = 1 then θ 6 else 1

def pathRetention (T : FiveShape) (θ : Parameters) (a b : Fin 5) : ℝ :=
  if a = b then 1 else
    θ ⟨a.val, by omega⟩ * θ ⟨b.val, by omega⟩ *
      (if T.side a = T.side b then 1 else inner θ (T.side a) * inner θ (T.side b))

def observed (T : FiveShape) (θ : Parameters) : PairData (Fin 5) :=
  fun a b => mix (θ 7) (pathRetention T θ a b)

def validParameters (θ : Parameters) (strict : Bool) : Prop :=
  0 ≤ θ 7 ∧ θ 7 < 1 ∧ ∀ i : Fin 8, i ≠ 7 →
    0 < θ i ∧ (if strict then θ i < 1 else θ i ≤ 1)

def detectable (T : FiveShape) (s : PairData (Fin 5)) : Prop :=
  (∀ a b i j k, [a, b, i, j, k].Nodup → (rowDifference s a b i j k = 0 ↔ T.Cherry a b)) ∧
  (∀ a b, T.Cherry a b → ∃ i j, [a, b, i, j].Nodup ∧ slope s a b i j ≠ 0)

def fittedMass {X : Type*} (s : PairData X) (a b i j : X) : ℝ :=
  max 0 (min 1 (numerator s a b i j / slope s a b i j))

def quartetWitness : PairData (Fin 4) :=
  fun i j => if i = j then 1 else
    let table : Fin 4 → Fin 4 → ℝ :=
      ![![625, 405, 197, 341], ![405, 625, 188, 314],
        ![197, 188, 625, 185], ![341, 314, 185, 625]]
    table i j / 625

def strictTriangles {X : Type*} (s : PairData X) (t : ℝ) : Prop :=
  ∀ i j k, [i, j, k].Nodup → 0 < triangleLine (s i j) (s j k) (s i k) t

abbrev QuartetPattern := Fin 4 → Fin 4

def countState (z : QuartetPattern) (a : Fin 4) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => z i = a)).card

def informative (z : QuartetPattern) : Prop :=
  ∃ a b : Fin 4, a ≠ b ∧ countState z a = 2 ∧ countState z b = 2

def uniform : Fin 4 → ℝ := fun _ => 1 / 4

def jcPattern (r : Fin 4 → ℝ) (z : ℝ) (x : QuartetPattern) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    transition uniform (r 0) a (x 0) * transition uniform (r 1) a (x 1) *
    transition uniform z a b * transition uniform (r 2) b (x 2) *
    transition uniform (r 3) b (x 3) / 4

noncomputable def informativeMass (p : QuartetPattern → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter informative, p x

noncomputable def filtered (p : QuartetPattern → ℝ) (x : QuartetPattern) : ℝ := by
  classical
  exact if informative x then p x / informativeMass p else 0

def frozen : QuartetPattern → ℝ := fun x =>
  if ∀ i : Fin 4, x i = x 0 then 1 / 4 else 0

def mixedPattern (p : QuartetPattern → ℝ) (c : ℝ) : QuartetPattern → ℝ :=
  fun x => (1 - c) * p x + c * frozen x

noncomputable def pairMarginal (p : QuartetPattern → ℝ) (i j : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ := fun a b =>
  ∑ x ∈ Finset.univ.filter (fun x : QuartetPattern => x i = a ∧ x j = b), p x

noncomputable def splitWeight (p : QuartetPattern → ℝ) (i j : Fin 4) : ℝ :=
  ∑ a : Fin 4, pairMarginal (filtered p) i j a a

def StateSymmetric (p : QuartetPattern → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (x : QuartetPattern), p (σ ∘ x) = p x

noncomputable def filteredLogDet (w : ℝ) : ℝ :=
  -2 * Real.log ((pairMatrix uniform ((4 * w - 1) / 3)).det)

end
end InvariantWeight
