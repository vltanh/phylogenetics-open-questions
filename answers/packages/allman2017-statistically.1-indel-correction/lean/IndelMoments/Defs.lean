module
public import Mathlib

-- BEGIN ORIGINAL SHARED DEFINITIONS Defs
@[expose] public section

/-!
Finite, explicit probability laws and observable count contrasts.
No probability or moment identity is an assumption in these definitions.
-/
namespace IndelMoments

noncomputable section

open scoped BigOperators

def sign (b : Bool) : ℝ := if b then 1 else -1

def bernoulli (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def productWeight {I : Type*} [Fintype I] (p : I → ℝ) (x : I → Bool) : ℝ :=
  ∏ i, bernoulli (p i) (x i)

def average {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x, productWeight p x * f x

def character {I : Type*} (S : Finset I) (x : I → Bool) : ℝ :=
  ∏ i ∈ S, sign (x i)

structure Window (I J : Type*) where
  original : Finset I
  inserted : Finset J

def windowSignal {I J : Type*} (W : Window I J)
    (x e : I → Bool) (z : J → Bool) : ℝ :=
  character W.original x * character W.original e * character W.inserted z

def sourceSignal {A I : Type*} [Fintype A]
    (windows : A → Finset I) (x : I → Bool) : ℝ :=
  ∑ a, character (windows a) x

def targetSignal {B I J : Type*} [Fintype B]
    (windows : B → Window I J) (weight : B → ℝ)
    (x e : I → Bool) (z : J → Bool) : ℝ :=
  ∑ b, weight b * windowSignal (windows b) x e z

/-- Uniform source signs, independent symmetric mutation multipliers of mean rho,
and independent uniform signs at inserted positions. This is an explicit finite sum. -/
def letterAverage {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho : ℝ) (f : (I → Bool) → (I → Bool) → (J → Bool) → ℝ) : ℝ :=
  average (fun _ : I => 1 / 2) fun x =>
    average (fun _ : I => (1 + rho) / 2) fun e =>
      average (fun _ : J => 1 / 2) fun z => f x e z

def wordCount {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) (w : Fin k → Bool) : ℝ :=
  ∑ a, if words a = w then 1 else 0

def countContrast {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) : ℝ :=
  ∑ w, wordCount words w * ∏ j, sign (w j)

def weightedWordCount {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) (w : Fin k → Bool) : ℝ :=
  ∑ a, weight a * if words a = w then 1 else 0

def weightedCountContrast {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) : ℝ :=
  ∑ w, weightedWordCount weight words w * ∏ j, sign (w j)

/-- Three normalized moments of a Bernoulli deletion/insertion channel.
p is survival, rho is substitution correlation, u is the probability of one insertion.
The full stochastic bridge is proved separately; these are not premises of that proof. -/
def momentOne (p rho : ℝ) : ℝ := p * rho
def momentTwo (p rho u : ℝ) : ℝ := (p * rho) ^ 2 * (1 - u)
def lengthRatio (p u : ℝ) : ℝ := p + u

def recoveredZero (a b : ℝ) : ℝ := b / a ^ 2
def recoveredInsertion (a b : ℝ) : ℝ := 1 - recoveredZero a b
def recoveredSurvival (a b r : ℝ) : ℝ := r - 1 + recoveredZero a b
def recoveredCorrelation (a b r : ℝ) : ℝ := a / recoveredSurvival a b r

def Admissible (p rho u : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ 0 < rho ∧ rho ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1

def FeasibleMoments (a b r : ℝ) : Prop :=
  0 < a ∧ 0 ≤ b ∧ b ≤ a ^ 2 ∧
    a ≤ recoveredSurvival a b r ∧ recoveredSurvival a b r ≤ 1

abbrev Slot (m : ℕ) := Fin m × Bool

/-- An inserted position precedes its original position. -/
def slotPosition {m : ℕ} (s : Slot m) : ℕ :=
  2 * s.1.val + if s.2 then 1 else 0

def slotActive {m : ℕ} (d b : Fin m → Bool) (s : Slot m) : Bool :=
  if s.2 then d s.1 else b s.1

def slotBit {m : ℕ} (x e z : Fin m → Bool) (s : Slot m) : Bool :=
  if s.2 then (x s.1 == e s.1) else z s.1

def oneSlotWord {m : ℕ} (x e z : Fin m → Bool) (s : Slot m) : Fin 1 → Bool :=
  fun _ => slotBit x e z s

def twoSlotWord {m : ℕ} (x e z : Fin m → Bool)
    (st : Slot m × Slot m) : Fin 2 → Bool :=
  fun j => if j = 0 then slotBit x e z st.1 else slotBit x e z st.2

def slotWindow {m : ℕ} (s : Slot m) : Window (Fin m) (Fin m) :=
  if s.2 then ⟨{s.1}, ∅⟩ else ⟨∅, {s.1}⟩

def pairWindow {m : ℕ} (s t : Slot m) : Window (Fin m) (Fin m) :=
  ⟨(slotWindow s).original ∪ (slotWindow t).original,
   (slotWindow s).inserted ∪ (slotWindow t).inserted⟩

def Adjacent {m : ℕ} (d b : Fin m → Bool) (s t : Slot m) : Prop :=
  slotPosition s < slotPosition t ∧ slotActive d b s = true ∧
    slotActive d b t = true ∧
    ∀ v : Slot m, slotPosition s < slotPosition v →
      slotPosition v < slotPosition t → slotActive d b v = false

noncomputable def adjacentWeight {m : ℕ}
    (d b : Fin m → Bool) (s t : Slot m) : ℝ := by
  classical
  exact if Adjacent d b s t then 1 else 0

def originalPairs {n : ℕ} (i : Fin n) : Finset (Fin (n + 1)) :=
  {i.castSucc, i.succ}

def oneProfile {m : ℕ} (d b : Fin m → Bool)
    (x e z : Fin m → Bool) : ℝ :=
  targetSignal slotWindow (fun s => if slotActive d b s then 1 else 0) x e z

noncomputable def twoProfile {m : ℕ} (d b : Fin m → Bool)
    (x e z : Fin m → Bool) : ℝ :=
  targetSignal (fun st : Slot m × Slot m => pairWindow st.1 st.2)
    (fun st => adjacentWeight d b st.1 st.2) x e z

def outputLength {m : ℕ} (d b : Fin m → Bool) : ℝ :=
  (∑ i, if d i then 1 else 0) + ∑ i, if b i then 1 else 0

def historyAverage {m : ℕ} (p u : ℝ)
    (f : (Fin m → Bool) → (Fin m → Bool) → ℝ) : ℝ :=
  average (fun _ : Fin m => p) fun d =>
    average (fun _ : Fin m => u) fun b => f d b

def fullOneMoment (m : ℕ) (p rho u : ℝ) : ℝ :=
  historyAverage p u fun d b =>
    letterAverage rho fun x e z =>
      sourceSignal (fun i : Fin m => {i}) x * oneProfile d b x e z

noncomputable def fullTwoMoment (n : ℕ) (p rho u : ℝ) : ℝ :=
  historyAverage p u fun d b : Fin (n + 1) → Bool =>
    letterAverage rho fun x e z =>
      sourceSignal originalPairs x * twoProfile d b x e z

def fullLengthMoment (m : ℕ) (p u : ℝ) : ℝ :=
  historyAverage p u (@outputLength m)

/-- Two independent branches share only the uniform ancestral signs. -/
def twoLeafLetterAverage {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho₁ rho₂ : ℝ)
    (f : (I → Bool) → (I → Bool) → (J → Bool) →
      (I → Bool) → (J → Bool) → ℝ) : ℝ :=
  average (fun _ : I => 1 / 2) fun x =>
    average (fun _ : I => (1 + rho₁) / 2) fun e₁ =>
      average (fun _ : J => 1 / 2) fun z₁ =>
        average (fun _ : I => (1 + rho₂) / 2) fun e₂ =>
          average (fun _ : J => 1 / 2) fun z₂ => f x e₁ z₁ e₂ z₂

def twoLeafHistoryAverage {m : ℕ} (p₁ u₁ p₂ u₂ : ℝ)
    (f : (Fin m → Bool) → (Fin m → Bool) →
      (Fin m → Bool) → (Fin m → Bool) → ℝ) : ℝ :=
  historyAverage p₁ u₁ fun d₁ b₁ =>
    historyAverage p₂ u₂ fun d₂ b₂ => f d₁ b₁ d₂ b₂

def leafOneMoment (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) : ℝ :=
  twoLeafHistoryAverage (m := m) p₁ u₁ p₂ u₂ fun d₁ b₁ d₂ b₂ =>
    twoLeafLetterAverage rho₁ rho₂ fun x e₁ z₁ e₂ z₂ =>
      oneProfile d₁ b₁ x e₁ z₁ * oneProfile d₂ b₂ x e₂ z₂

def leafTwoMoment (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) : ℝ :=
  twoLeafHistoryAverage (m := m) p₁ u₁ p₂ u₂ fun d₁ b₁ d₂ b₂ =>
    twoLeafLetterAverage rho₁ rho₂ fun x e₁ z₁ e₂ z₂ =>
      twoProfile d₁ b₁ x e₁ z₁ * twoProfile d₂ b₂ x e₂ z₂

/-- A finite polynomial: each ordered ancestral endpoint pair contributes once.
The exponent counts ancestral positions strictly between the endpoints. -/
def gapPolynomial (m : ℕ) (d : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i < j then d ^ (j.val - i.val - 1) else 0

def leafAmplitude (p₁ rho₁ p₂ rho₂ : ℝ) : ℝ := p₁ * p₂ * (rho₁ * rho₂)
def leafNoInsertion (u₁ u₂ : ℝ) : ℝ := (1 - u₁) * (1 - u₂)
def leafSharedGap (p₁ u₁ p₂ u₂ : ℝ) : ℝ :=
  ((1 - p₁) * (1 - p₂)) * leafNoInsertion u₁ u₂

def fullLengthSecondMoment (m : ℕ) (p u : ℝ) : ℝ :=
  historyAverage p u fun d b : Fin m → Bool => outputLength d b ^ 2

def fullLengthVariance (m : ℕ) (p u : ℝ) : ℝ :=
  fullLengthSecondMoment m p u - fullLengthMoment m p u ^ 2

def lengthVarianceRatio (p u : ℝ) : ℝ := p * (1 - p) + u * (1 - u)

end

end IndelMoments
-- END ORIGINAL SHARED DEFINITIONS Defs

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeLaw
namespace IndelMoments.Tree

noncomputable section

abbrev Law (α : Type*) := List (ℝ × α)

def mean {α : Type*} : Law α → (α → ℝ) → ℝ
  | [], _ => 0
  | a :: rest, f => a.1 * f a.2 + mean rest f

def point {α : Type*} (x : α) : Law α := [(1, x)]

def scale {α : Type*} (w : ℝ) (μ : Law α) : Law α :=
  μ.map fun a => (w * a.1, a.2)

def bind {α β : Type*} : Law α → (α → Law β) → Law β
  | [], _ => []
  | a :: rest, f => scale a.1 (f a.2) ++ bind rest f

def mapped {α β : Type*} (μ : Law α) (f : α → β) : Law β :=
  bind μ fun x => point (f x)

def bernoulliLaw (p : ℝ) : Law Bool := [(p, true), (1 - p, false)]

def Valid {α : Type*} (μ : Law α) : Prop :=
  mean μ (fun _ => 1) = 1 ∧ ∀ a ∈ μ, 0 ≤ a.1

structure Parameters where
  survival : ℝ
  correlation : ℝ
  insertion : ℝ

def Parameters.Valid (θ : Parameters) : Prop :=
  0 ≤ θ.survival ∧ θ.survival ≤ 1 ∧
    0 ≤ θ.correlation ∧ θ.correlation ≤ 1 ∧
    0 ≤ θ.insertion ∧ θ.insertion ≤ 1

def growth (θ : Parameters) : ℝ := θ.survival + θ.insertion

def attenuation (θ : Parameters) : ℝ := θ.survival * θ.correlation

def offspringVariance (θ : Parameters) : ℝ :=
  θ.survival * (1 - θ.survival) + θ.insertion * (1 - θ.insertion)

def siteLaw (θ : Parameters) (x : Bool) : Law (List Bool) :=
  bind (bernoulliLaw θ.survival) fun d =>
    bind (bernoulliLaw θ.insertion) fun b =>
      bind (bernoulliLaw ((1 + θ.correlation) / 2)) fun e =>
        mapped (bernoulliLaw (1 / 2)) fun z =>
          (if b then [z] else []) ++ (if d then [x == e] else [])

def channel (θ : Parameters) : List Bool → Law (List Bool)
  | [] => point []
  | x :: xs => bind (siteLaw θ x) fun a =>
      mapped (channel θ xs) fun b => a ++ b

def uniformString : ℕ → Law (List Bool)
  | 0 => point []
  | n + 1 => bind (bernoulliLaw (1 / 2)) fun x =>
      mapped (uniformString n) fun xs => x :: xs

def along : List Parameters → List Bool → Law (List Bool)
  | [], x => point x
  | θ :: rest, x => bind (channel θ x) (along rest)

def lengthStat (x : List Bool) : ℝ := x.length

def signStat (x : List Bool) : ℝ := (x.map IndelMoments.sign).sum

def pairStat (x : List Bool) : ℝ := (signStat x ^ 2 - lengthStat x) / 2

def mixedStat (x : List Bool) : ℝ := lengthStat x * signStat x

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeLaw

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeChannel
namespace IndelMoments.Tree

noncomputable section

def pathGrowth : List Parameters → ℝ
  | [] => 1
  | θ :: rest => growth θ * pathGrowth rest

def pathAttenuation : List Parameters → ℝ
  | [] => 1
  | θ :: rest => attenuation θ * pathAttenuation rest

def pathIntercept : List Parameters → ℝ
  | [] => 0
  | θ :: rest => pathGrowth rest * (1 - θ.survival) + pathIntercept rest

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeChannel

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeUniform
namespace IndelMoments.Tree

noncomputable section

def offspringLaw (θ : Parameters) : Law ℕ :=
  bind (bernoulliLaw θ.survival) fun d =>
    mapped (bernoulliLaw θ.insertion) fun b =>
      (if d then 1 else 0) + (if b then 1 else 0)

def lengthChannel (θ : Parameters) : ℕ → Law ℕ
  | 0 => point 0
  | n + 1 => bind (offspringLaw θ) fun a =>
      mapped (lengthChannel θ n) fun b => a + b

def lengthAlong : List Parameters → ℕ → Law ℕ
  | [], n => point n
  | θ :: rest, n => bind (lengthChannel θ n) (lengthAlong rest)

def rootedPath (path : List Parameters) (m : ℕ) : Law (List Bool) :=
  bind (uniformString m) (along path)

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeUniform

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeMarginal
namespace IndelMoments.Tree

noncomputable section

inductive Evolution where
  | tip : Evolution
  | edge : Parameters → Evolution → Evolution
  | fork : Evolution → Evolution → Evolution

def Observation : Evolution → Type
  | .tip => List Bool
  | .edge _ t => Observation t
  | .fork t u => Observation t × Observation u

-- Dependent output types must reduce during current implicit-transparency matching.
attribute [reducible] Observation

def Evolution.Valid : Evolution → Prop
  | .tip => True
  | .edge θ t => θ.Valid ∧ t.Valid
  | .fork t u => t.Valid ∧ u.Valid

def generate : (t : Evolution) → List Bool → Law (Observation t)
  | .tip, x => point x
  | .edge θ t, x => bind (channel θ x) (generate t)
  | .fork t u, x => bind (generate t x) fun a =>
      mapped (generate u x) fun b => (a, b)

inductive TipRoute : Evolution → Type
  | tip : TipRoute .tip
  | edge (θ : Parameters) {t : Evolution} (route : TipRoute t) : TipRoute (.edge θ t)
  | left {t u : Evolution} (route : TipRoute t) : TipRoute (.fork t u)
  | right {t u : Evolution} (route : TipRoute u) : TipRoute (.fork t u)

def tipPath : {t : Evolution} → TipRoute t → List Parameters
  | _, .tip => []
  | _, .edge θ route => θ :: tipPath route
  | _, .left route => tipPath route
  | _, .right route => tipPath route

def tipValue : {t : Evolution} → TipRoute t → Observation t → List Bool
  | _, .tip, x => x
  | _, .edge _ route, x => tipValue route x
  | _, .left route, x => tipValue route x.1
  | _, .right route, x => tipValue route x.2

inductive TreeContext where
  | hole : TreeContext
  | edge : Parameters → TreeContext → TreeContext
  | left : TreeContext → Evolution → TreeContext
  | right : Evolution → TreeContext → TreeContext

def plug : TreeContext → Evolution → Evolution
  | .hole, t => t
  | .edge θ context, t => .edge θ (plug context t)
  | .left context sibling, t => .fork (plug context t) sibling
  | .right sibling context, t => .fork sibling (plug context t)

def contextPath : TreeContext → List Parameters
  | .hole => []
  | .edge θ context => θ :: contextPath context
  | .left context _ => contextPath context
  | .right _ context => contextPath context

def focusValue : (context : TreeContext) → {t : Evolution} →
    Observation (plug context t) → Observation t
  | .hole, _, x => x
  | .edge _ context, _, x => focusValue context x
  | .left context _, _, x => focusValue context x.1
  | .right _ context, _, x => focusValue context x.2

def forkLaw (trunk left right : List Parameters) (x : List Bool) :
    Law (List Bool × List Bool) :=
  bind (along trunk x) fun z =>
    bind (along left z) fun a =>
      mapped (along right z) fun b => (a, b)

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeMarginal

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeFork
namespace IndelMoments.Tree

noncomputable section

def nodeMean (trunk : List Parameters) (m : ℕ) : ℝ :=
  mean (rootedPath trunk m) lengthStat

def nodeSecond (trunk : List Parameters) (m : ℕ) : ℝ :=
  mean (rootedPath trunk m) (fun x => lengthStat x ^ 2)

def nodeVariance (trunk : List Parameters) (m : ℕ) : ℝ :=
  nodeSecond trunk m - nodeMean trunk m ^ 2

def forkMoment (trunk left right : List Parameters) (m : ℕ)
    (f g : List Bool → ℝ) : ℝ :=
  mean (bind (uniformString m) (forkLaw trunk left right))
    (fun observed => f observed.1 * g observed.2)

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeFork

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeRecovery
open scoped BigOperators

namespace IndelMoments.Tree

noncomputable section

def normalizedLengthCovariance (mi mj ll : ℝ) : ℝ :=
  (ll - mi * mj) / (mi * mj)

def ancestralMeanFromMoments (mi mj ll ss qq : ℝ) : ℝ :=
  (1 + normalizedLengthCovariance mi mj ll - 2 * qq / ss ^ 2)⁻¹

def pathInterceptFromMoments (mi r ss ts : ℝ) : ℝ :=
  ts / ss - mi * (1 + r)

def edgeSurvivalFromMoments (mv mi upper lower : ℝ) : ℝ :=
  1 - (upper - lower) * mv / mi

def edgeInsertionFromMoments (mw mv p : ℝ) : ℝ := mv / mw - p

def substitutionProductFromMoments (mv ss survivalProduct : ℝ) : ℝ :=
  ss / (mv * survivalProduct)

def substitutionSquareFromMoments (mi mj ss growthProduct survivalProduct : ℝ) : ℝ :=
  ss ^ 2 / (mi * mj) * growthProduct / survivalProduct ^ 2

def attenuationDistance (r : ℝ) : ℝ := -Real.log r

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeRecovery

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeTopology
namespace IndelMoments.TreeTopology

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

variable {β : Type*} [LinearOrder β] [Zero β]

structure Hierarchy (α : Type*) [Fintype α] [DecidableEq α] where
  clusters : Finset (Finset α)
  nonempty : ∀ C ∈ clusters, C.Nonempty
  root_mem : Finset.univ ∈ clusters
  singleton_mem : ∀ a : α, {a} ∈ clusters
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters,
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

namespace Hierarchy

def IsPairAncestor (H : Hierarchy α) (a b : α) (C : Finset α) : Prop :=
  C ∈ H.clusters ∧ a ∈ C ∧ b ∈ C ∧
    ∀ D ∈ H.clusters, a ∈ D → b ∈ D → C ⊆ D

def pairAncestor (H : Hierarchy α) (a b : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => ∀ C ∈ H.clusters, a ∈ C → b ∈ C → x ∈ C)

def InternalHeights (H : Hierarchy α) (height : Finset α → β) : Prop :=
  ∀ A ∈ H.clusters, ∀ B ∈ H.clusters,
    2 ≤ A.card → A ⊆ B → A ≠ B → height B < height A

def cophenetic (H : Hierarchy α) (height : Finset α → β) (a b : α) : β :=
  if a = b then 0 else height (H.pairAncestor a b)

end Hierarchy

def thresholdCluster (R : α → α → β) (a : α) (t : β) : Finset α :=
  Finset.univ.filter (fun b => b = a ∨ t ≤ R a b)

def recoverHierarchy (R : α → α → β) : Finset (Finset α) :=
  (Finset.univ.image (fun a : α => ({a} : Finset α))) ∪
    ((Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)).image
      (fun p => thresholdCluster R p.1 (R p.1 p.2)))

end

end IndelMoments.TreeTopology
-- END ORIGINAL SHARED DEFINITIONS TreeTopology

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeObservedRecovery
namespace IndelMoments.Tree

noncomputable section

def Parameters.Positive (θ : Parameters) : Prop :=
  θ.Valid ∧ 0 < θ.survival ∧ 0 < θ.correlation

def PathPositive (path : List Parameters) : Prop :=
  ∀ θ ∈ path, θ.Positive

def forkRelativeVariance (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  normalizedLengthCovariance
    (forkMoment trunk left right m lengthStat (fun _ => 1))
    (forkMoment trunk left right m (fun _ => 1) lengthStat)
    (forkMoment trunk left right m lengthStat lengthStat)

def forkAncestorMean (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  ancestralMeanFromMoments
    (forkMoment trunk left right m lengthStat (fun _ => 1))
    (forkMoment trunk left right m (fun _ => 1) lengthStat)
    (forkMoment trunk left right m lengthStat lengthStat)
    (forkMoment trunk left right m signStat signStat)
    (forkMoment trunk left right m pairStat pairStat)

def forkIntercept (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  pathInterceptFromMoments
    (forkMoment trunk left right m lengthStat (fun _ => 1))
    (forkRelativeVariance trunk left right m)
    (forkMoment trunk left right m signStat signStat)
    (forkMoment trunk left right m mixedStat signStat)

def pathSurvival : List Parameters → ℝ
  | [] => 1
  | θ :: rest => θ.survival * pathSurvival rest

def pathCorrelation : List Parameters → ℝ
  | [] => 1
  | θ :: rest => θ.correlation * pathCorrelation rest

def pathSubstitutionDistance : List Parameters → ℝ
  | [] => 0
  | θ :: rest => attenuationDistance θ.correlation + pathSubstitutionDistance rest

def forkPureCorrelation (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  substitutionProductFromMoments (forkAncestorMean trunk left right m)
    (forkMoment trunk left right m signStat signStat)
    (pathSurvival left * pathSurvival right)

def observedTreeMoment (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u) (m : ℕ)
    (f g : List Bool → ℝ) : ℝ :=
  mean (bind (uniformString m) (generate (plug context (.fork t u))))
    (fun observed =>
      let focused := focusValue context observed
      f (tipValue left focused.1) * g (tipValue right focused.2))

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeObservedRecovery

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeTopologyObserved
namespace IndelMoments.Tree

noncomputable section

open IndelMoments.TreeTopology

def liftRoute : (context : TreeContext) → {t : Evolution} →
    TipRoute t → TipRoute (plug context t)
  | .hole, _, route => route
  | .edge θ context, _, route => .edge θ (liftRoute context route)
  | .left context sibling, _, route => .left (liftRoute context route)
  | .right sibling context, _, route => .right (liftRoute context route)

structure PairPlacement (t : Evolution) (first second : TipRoute t)
    (trunk : List Parameters) where
  context : TreeContext
  leftTree : Evolution
  rightTree : Evolution
  left : TipRoute leftTree
  right : TipRoute rightTree
  tree_eq : plug context (.fork leftTree rightTree) = t
  first_eq : HEq (liftRoute context (TipRoute.left (u := rightTree) left)) first
  second_eq : HEq (liftRoute context (TipRoute.right (t := leftTree) right)) second
  ancestor_path : contextPath context = trunk
  left_positive : PathPositive (tipPath left)
  right_positive : PathPositive (tipPath right)

def routeMoment {t : Evolution} (first second : TipRoute t) (m : ℕ)
    (f g : List Bool → ℝ) : ℝ :=
  mean (bind (uniformString m) (generate t))
    (fun observed => f (tipValue first observed) * g (tipValue second observed))

def routeRelativeVariance {t : Evolution} (first second : TipRoute t) (m : ℕ) : ℝ :=
  normalizedLengthCovariance
    (routeMoment first second m lengthStat (fun _ => 1))
    (routeMoment first second m (fun _ => 1) lengthStat)
    (routeMoment first second m lengthStat lengthStat)

def treeCovarianceMatrix {α : Type*} [DecidableEq α] {t : Evolution}
    (leaf : α → TipRoute t) (m : ℕ) (a b : α) : ℝ :=
  if a = b then 0 else routeRelativeVariance (leaf a) (leaf b) m

structure TopologyPlacement {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) (t : Evolution) (leaf : α → TipRoute t) where
  nodePath : Finset α → List Parameters
  root_path : nodePath Finset.univ = []
  node_positive : ∀ C ∈ H.clusters, PathPositive (nodePath C)
  pairs : ∀ a b : α, a ≠ b →
    PairPlacement t (leaf a) (leaf b) (nodePath (H.pairAncestor a b)) ⊕
      PairPlacement t (leaf b) (leaf a) (nodePath (H.pairAncestor a b))
  nested_paths : ∀ A ∈ H.clusters, ∀ B ∈ H.clusters,
    2 ≤ A.card → A ⊆ B → A ≠ B →
    ∃ extension : List Parameters,
      nodePath A = nodePath B ++ extension ∧ PathPositive extension ∧
      (∀ θ ∈ extension, 0 < offspringVariance θ) ∧ extension ≠ []

def placedHeight {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (m : ℕ) (C : Finset α) : ℝ :=
  nodeVariance (placement.nodePath C) m / nodeMean (placement.nodePath C) m ^ 2

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeTopologyObserved

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeIndelQuotient
namespace IndelMoments.Tree

noncomputable section

attribute [local instance] Classical.propDecidable

def PureIndel (θ : Parameters) : Prop := θ.survival = 1 ∧ θ.insertion = 0

def PurePath (path : List Parameters) : Prop := ∀ θ ∈ path, PureIndel θ

def erasePure (path : List Parameters) : List Parameters := by
  classical
  exact path.filter (fun θ => decide (¬ PureIndel θ))

def nodeLabel (trunk : List Parameters) (m : ℕ) : ℝ ×ₗ ℝ :=
  toLex (nodeVariance trunk m / nodeMean trunk m ^ 2, nodeMean trunk m)

def quotientPureCorrelation (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  substitutionProductFromMoments (forkAncestorMean trunk left right m)
    (forkMoment trunk left right m signStat signStat)
    (pathSurvival (erasePure left) * pathSurvival (erasePure right))

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeIndelQuotient

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeLexTopologyObserved
namespace IndelMoments.Tree

noncomputable section

open IndelMoments.TreeTopology

def routeAncestorMean {t : Evolution} (first second : TipRoute t) (m : ℕ) : ℝ :=
  ancestralMeanFromMoments
    (routeMoment first second m lengthStat (fun _ => 1))
    (routeMoment first second m (fun _ => 1) lengthStat)
    (routeMoment first second m lengthStat lengthStat)
    (routeMoment first second m signStat signStat)
    (routeMoment first second m pairStat pairStat)

def routeLexLabel {t : Evolution} (first second : TipRoute t) (m : ℕ) : ℝ ×ₗ ℝ :=
  toLex (routeRelativeVariance first second m, routeAncestorMean first second m)

def treeLexMatrix {α : Type*} [DecidableEq α] {t : Evolution}
    (leaf : α → TipRoute t) (m : ℕ) (a b : α) : ℝ ×ₗ ℝ :=
  if a = b then 0 else routeLexLabel (leaf a) (leaf b) m

structure QuotientPairPlacement (t : Evolution) (first second : TipRoute t)
    (representative : List Parameters) where
  pureTail : List Parameters
  tail_positive : PathPositive pureTail
  tail_pure : PurePath pureTail
  original : PairPlacement t first second (representative ++ pureTail)

structure LexTopologyPlacement {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) (t : Evolution) (leaf : α → TipRoute t) where
  nodePath : Finset α → List Parameters
  root_path : nodePath Finset.univ = []
  node_positive : ∀ C ∈ H.clusters, PathPositive (nodePath C)
  pairs : ∀ a b : α, a ≠ b →
    QuotientPairPlacement t (leaf a) (leaf b) (nodePath (H.pairAncestor a b)) ⊕
      QuotientPairPlacement t (leaf b) (leaf a) (nodePath (H.pairAncestor a b))
  nested_paths : ∀ A ∈ H.clusters, ∀ B ∈ H.clusters,
    2 ≤ A.card → A ⊆ B → A ≠ B →
    ∃ extension : List Parameters,
      nodePath A = nodePath B ++ extension ∧ PathPositive extension ∧
      ∃ θ ∈ extension, ¬ PureIndel θ

def placedLexHeight {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (m : ℕ) (C : Finset α) : ℝ ×ₗ ℝ :=
  nodeLabel (placement.nodePath C) m

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeLexTopologyObserved

-- BEGIN ORIGINAL SHARED DEFINITIONS TreeNormalizedMetric
namespace IndelMoments.Tree

noncomputable section

def edgeNormalizedCorrelation (θ : Parameters) : ℝ := attenuation θ ^ 2 / growth θ

def pathNormalizedCorrelation : List Parameters → ℝ
  | [] => 1
  | θ :: rest => edgeNormalizedCorrelation θ * pathNormalizedCorrelation rest

def normalizedSignMoment (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  (forkMoment trunk left right m signStat signStat) ^ 2 /
    (forkMoment trunk left right m lengthStat (fun _ => 1) *
      forkMoment trunk left right m (fun _ => 1) lengthStat)

end

end IndelMoments.Tree
-- END ORIGINAL SHARED DEFINITIONS TreeNormalizedMetric
