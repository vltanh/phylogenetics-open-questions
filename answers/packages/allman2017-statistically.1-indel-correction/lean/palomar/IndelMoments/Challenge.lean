module
public import Mathlib

-- BEGIN SHARED DEFINITIONS Defs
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
-- END SHARED DEFINITIONS Defs

namespace IndelMomentsChallenge

noncomputable section

open IndelMoments
open scoped BigOperators

attribute [local instance] Classical.propDecidable

section

open scoped BigOperators

/-- Appendix: finite sign and count identities: walsh_orthogonality. -/
theorem walsh_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) :
    average (fun _ : I => (1 : ℝ) / 2)
      (fun x => character S x * character T x) = if S = T then 1 else 0 := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: finite sign and count identities: window_cross_moment. -/
theorem window_cross_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho : ℝ) (S : Finset I) (W : Window I J) :
    letterAverage rho (fun x e z => character S x * windowSignal W x e z) =
      if S = W.original ∧ W.inserted = ∅ then rho ^ S.card else 0 := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: finite sign and count identities: conditional_cross_moment. -/
theorem conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho : ℝ) (a : A → Finset I) (b : B → Window I J) (weight : B → ℝ) :
    letterAverage rho (fun x e z => sourceSignal a x * targetSignal b weight x e z) =
      ∑ i, ∑ j, weight j *
        (if a i = (b j).original ∧ (b j).inserted = ∅ then rho ^ (a i).card else 0) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: finite sign and count identities: count_contrast_eq. -/
theorem count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) :
    countContrast words = ∑ a, ∏ j, sign (words a j) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: finite sign and count identities: weighted_count_contrast_eq. -/
theorem weighted_count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) :
    weightedCountContrast weight words = ∑ a, weight a * ∏ j, sign (words a j) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: one_profile_count_identity. -/
theorem one_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    oneProfile d b x e z =
      weightedCountContrast (fun s => if slotActive d b s then 1 else 0)
        (oneSlotWord x e z) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: two_profile_count_identity. -/
theorem two_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    twoProfile d b x e z =
      weightedCountContrast (fun st => adjacentWeight d b st.1 st.2)
        (twoSlotWord x e z) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: adjacent_originals_iff. -/
theorem adjacent_originals_iff {n : ℕ} (d b : Fin (n + 1) → Bool) (i : Fin n) :
    Adjacent d b (i.castSucc, true) (i.succ, true) ↔
      d i.castSucc = true ∧ d i.succ = true ∧ b i.succ = false := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: conditional_one_moment. -/
theorem conditional_one_moment {m : ℕ} (rho : ℝ) (d b : Fin m → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal (fun i : Fin m => {i}) x * oneProfile d b x e z) =
      rho * ∑ i, if d i then 1 else 0 := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: conditional_two_moment. -/
theorem conditional_two_moment {n : ℕ} (rho : ℝ)
    (d b : Fin (n + 1) → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal originalPairs x * twoProfile d b x e z) =
      rho ^ 2 * ∑ i : Fin n,
        (if d i.castSucc then 1 else 0) * (if d i.succ then 1 else 0) *
          (if b i.succ then 0 else 1) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: exact_one_moment. -/
theorem exact_one_moment (m : ℕ) (p rho u : ℝ) :
    fullOneMoment m p rho u = (m : ℝ) * momentOne p rho := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: exact_two_moment. -/
theorem exact_two_moment (n : ℕ) (p rho u : ℝ) :
    fullTwoMoment n p rho u = (n : ℝ) * momentTwo p rho u := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor count and length moments: exact_length_moment. -/
theorem exact_length_moment (m : ℕ) (p u : ℝ) :
    fullLengthMoment m p u = (m : ℝ) * lengthRatio p u := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor inverse and feasible image: recovered_parameters. -/
theorem recovered_parameters (p rho u : ℝ) (hp : p ≠ 0) (hr : rho ≠ 0) :
    recoveredInsertion (momentOne p rho) (momentTwo p rho u) = u ∧
    recoveredSurvival (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = p ∧
    recoveredCorrelation (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = rho := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor inverse and feasible image: moment_map_injective. -/
theorem moment_map_injective {p rho u p' rho' u' : ℝ}
    (hp : p ≠ 0) (hr : rho ≠ 0) (hp' : p' ≠ 0) (hr' : rho' ≠ 0)
    (ha : momentOne p rho = momentOne p' rho')
    (hb : momentTwo p rho u = momentTwo p' rho' u')
    (hc : lengthRatio p u = lengthRatio p' u') :
    p = p' ∧ rho = rho' ∧ u = u' := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor inverse and feasible image: moments_feasible. -/
theorem moments_feasible {p rho u : ℝ} (h : Admissible p rho u) :
    FeasibleMoments (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor inverse and feasible image: feasible_recovery. -/
theorem feasible_recovery {a b r : ℝ} (h : FeasibleMoments a b r) :
    Admissible (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) ∧
    momentOne (recoveredSurvival a b r) (recoveredCorrelation a b r) = a ∧
    momentTwo (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) = b ∧
    lengthRatio (recoveredSurvival a b r) (recoveredInsertion a b) = r := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: observed-ancestor inverse and feasible image: feasible_iff_exists. -/
theorem feasible_iff_exists {a b r : ℝ} :
    FeasibleMoments a b r ↔ ∃ p rho u : ℝ, Admissible p rho u ∧
      momentOne p rho = a ∧ momentTwo p rho u = b ∧ lengthRatio p u = r := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: two_leaf_window_moment. -/
theorem two_leaf_window_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho₁ rho₂ : ℝ) (W₁ W₂ : Window I J) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      windowSignal W₁ x e₁ z₁ * windowSignal W₂ x e₂ z₂) =
      if W₁.original = W₂.original ∧ W₁.inserted = ∅ ∧ W₂.inserted = ∅
      then (rho₁ * rho₂) ^ W₁.original.card else 0 := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: two_leaf_conditional_cross_moment. -/
theorem two_leaf_conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho₁ rho₂ : ℝ) (a : A → Window I J) (b : B → Window I J)
    (v : A → ℝ) (w : B → ℝ) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      targetSignal a v x e₁ z₁ * targetSignal b w x e₂ z₂) =
      ∑ i, ∑ j, (v i * w j) *
        (if (a i).original = (b j).original ∧
          (a i).inserted = ∅ ∧ (b j).inserted = ∅
        then (rho₁ * rho₂) ^ (a i).original.card else 0) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: two_leaf_conditional_two. -/
theorem two_leaf_conditional_two {m : ℕ} (rho₁ rho₂ : ℝ)
    (d₁ b₁ d₂ b₂ : Fin m → Bool) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      twoProfile d₁ b₁ x e₁ z₁ * twoProfile d₂ b₂ x e₂ z₂) =
      (rho₁ * rho₂) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        adjacentWeight d₁ b₁ (i, true) (j, true) *
          adjacentWeight d₂ b₂ (i, true) (j, true) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: adjacent_originals_gap_iff. -/
theorem adjacent_originals_gap_iff {m : ℕ} (d b : Fin m → Bool)
    (i j : Fin m) (hij : i < j) :
    Adjacent d b (i, true) (j, true) ↔
      d i = true ∧ d j = true ∧
        (∀ k ∈ Finset.Ioo i j, d k = false) ∧
        (∀ k ∈ Finset.Ioc i j, b k = false) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: history_adjacent_gap. -/
theorem history_adjacent_gap {m : ℕ} (p u : ℝ)
    (i j : Fin m) (hij : i < j) :
    historyAverage p u (fun d b => adjacentWeight d b (i, true) (j, true)) =
      p ^ 2 * (1 - p) ^ (j.val - i.val - 1) * (1 - u) ^ (j.val - i.val) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: two_leaf_exact_one. -/
theorem two_leaf_exact_one (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafOneMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      (m : ℝ) * leafAmplitude p₁ rho₁ p₂ rho₂ := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: two_leaf_exact_two. -/
theorem two_leaf_exact_two (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafTwoMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafAmplitude p₁ rho₁ p₂ rho₂ ^ 2 * leafNoInsertion u₁ u₂ *
        gapPolynomial m (leafSharedGap p₁ u₁ p₂ u₂) := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: gap_polynomial_positive. -/
theorem gap_polynomial_positive (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    0 < gapPolynomial (n + 2) d := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: shared deletion gaps and exact overlapping two-leaf counts: positive_triple_products_injective. -/
theorem positive_triple_products_injective (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (h₁₂ : a₁ * a₂ = b₁ * b₂) (h₁₃ : a₁ * a₃ = b₁ * b₃)
    (h₂₃ : a₂ * a₃ = b₂ * b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: emitted-length moments: exact_length_second_moment. -/
theorem exact_length_second_moment (m : ℕ) (p u : ℝ) :
    fullLengthSecondMoment m p u =
      (m : ℝ) * lengthVarianceRatio p u + ((m : ℝ) * lengthRatio p u) ^ 2 := by
  sorry

end

section

open scoped BigOperators

/-- Appendix: emitted-length moments: exact_length_variance. -/
theorem exact_length_variance (m : ℕ) (p u : ℝ) :
    fullLengthVariance m p u = (m : ℝ) * lengthVarianceRatio p u := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: length_moments_unordered_iff. -/
theorem length_moments_unordered_iff {p u q v : ℝ} :
    (lengthRatio p u = lengthRatio q v ∧
      lengthVarianceRatio p u = lengthVarianceRatio q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: length_observations_unordered_iff. -/
theorem length_observations_unordered_iff (m : ℕ) (hm : 0 < m)
    (p u q v : ℝ) :
    (fullLengthMoment m p u = fullLengthMoment m q v ∧
      fullLengthVariance m p u = fullLengthVariance m q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: shared_gap_determined. -/
theorem shared_gap_determined {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂) :
    leafSharedGap p₁ u₁ p₂ u₂ = leafSharedGap q₁ v₁ q₂ v₂ := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: leaf_observation_invariants. -/
theorem leaf_observation_invariants (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂)
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂)
    (hc₁ : leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂)
    (hc₂ : leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) :
    leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂ := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: leaf_observation_equivalence. -/
theorem leaf_observation_equivalence (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂) :
    (lengthRatio p₁ u₁ = lengthRatio q₁ v₁ ∧
      lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁ ∧
      lengthRatio p₂ u₂ = lengthRatio q₂ v₂ ∧
      lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂ ∧
      leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂ ∧
      leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) ↔
    (((q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁)) ∧
      ((q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂)) ∧
      leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂) := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: nonboundary_label_classification. -/
theorem nonboundary_label_classification {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ≠ 1)
    (h₁ : (q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁))
    (h₂ : (q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂))
    (hH : leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂) :
    (q₁ = p₁ ∧ v₁ = u₁ ∧ q₂ = p₂ ∧ v₂ = u₂) ∨
      (q₁ = u₁ ∧ v₁ = p₁ ∧ q₂ = u₂ ∧ v₂ = p₂ ∧
        leafNoInsertion u₁ u₂ = (1 - p₁) * (1 - p₂)) := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: correlation_product_recovered. -/
theorem correlation_product_recovered (p₁ rho₁ p₂ rho₂ : ℝ)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    leafAmplitude p₁ rho₁ p₂ rho₂ / (p₁ * p₂) = rho₁ * rho₂ := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: positive_correlation_factorization. -/
theorem positive_correlation_factorization (r : ℝ) :
    (∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ a * b = r) ↔
      0 < r ∧ r ≤ 1 := by
  sorry

end

section

/-- Appendix: complete two-leaf observation fiber and ambiguity: two_leaf_observational_collision. -/
theorem two_leaf_observational_collision (m : ℕ) :
    fullLengthMoment m (4 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (4 / 5) ∧
    fullLengthVariance m (4 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (4 / 5) ∧
    fullLengthMoment m (1 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (1 / 5) ∧
    fullLengthVariance m (1 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (1 / 5) ∧
    leafOneMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafOneMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    leafTwoMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafTwoMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    (1 : ℝ) * 1 ≠ 1 * (4 / 9) := by
  sorry

end

section

/-- Appendix: hidden-ancestor three-leaf star identification: three_leaf_star_identifiable. -/
theorem three_leaf_star_identifiable (n : ℕ)
    (p rho u q sigma v : Fin 3 → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hrho : ∀ i, 0 < rho i ∧ rho i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i < 1)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (hsigma : ∀ i, 0 < sigma i ∧ sigma i ≤ 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i < 1)
    (hmean : ∀ i, fullLengthMoment (n + 2) (p i) (u i) =
      fullLengthMoment (n + 2) (q i) (v i))
    (hvariance : ∀ i, fullLengthVariance (n + 2) (p i) (u i) =
      fullLengthVariance (n + 2) (q i) (v i))
    (hone : ∀ i j, i < j →
      leafOneMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafOneMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j))
    (htwo : ∀ i j, i < j →
      leafTwoMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafTwoMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j)) :
    (∀ i, p i = q i) ∧ (∀ i, rho i = sigma i) ∧ (∀ i, u i = v i) := by
  sorry

end

section

open IndelMoments.Tree

/-- Finite literal-string probability laws and validity: mean_bind. -/
theorem mean_bind {α β : Type*} (μ : Law α) (f : α → Law β) (g : β → ℝ) :
    mean (bind μ f) g = mean μ (fun x => mean (f x) g) := by
  sorry

end

section

open IndelMoments.Tree

/-- Finite literal-string probability laws and validity: mean_mapped. -/
theorem mean_mapped {α β : Type*} (μ : Law α) (f : α → β) (g : β → ℝ) :
    mean (mapped μ f) g = mean μ (fun x => g (f x)) := by
  sorry

end

section

open IndelMoments.Tree

/-- Finite literal-string probability laws and validity: bind_valid. -/
theorem bind_valid {α β : Type*} (μ : Law α) (f : α → Law β)
    (hμ : Valid μ) (hf : ∀ x, Valid (f x)) : Valid (bind μ f) := by
  sorry

end

section

open IndelMoments.Tree

/-- Finite literal-string probability laws and validity: channel_valid. -/
theorem channel_valid (θ : Parameters) (hθ : θ.Valid) (x : List Bool) :
    Valid (channel θ x) := by
  sorry

end

section

open IndelMoments.Tree

/-- Finite literal-string probability laws and validity: uniform_valid. -/
theorem uniform_valid (m : ℕ) : Valid (uniformString m) := by
  sorry

end

section

open IndelMoments.Tree

/-- Finite literal-string probability laws and validity: along_valid. -/
theorem along_valid (path : List Parameters)
    (hpath : ∀ θ ∈ path, θ.Valid) (x : List Bool) : Valid (along path x) := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: channel_mean_length. -/
theorem channel_mean_length (θ : Parameters) (x : List Bool) :
    mean (channel θ x) lengthStat = growth θ * lengthStat x := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: channel_mean_sign. -/
theorem channel_mean_sign (θ : Parameters) (x : List Bool) :
    mean (channel θ x) signStat = attenuation θ * signStat x := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: channel_mean_pair. -/
theorem channel_mean_pair (θ : Parameters) (x : List Bool) :
    mean (channel θ x) pairStat = attenuation θ ^ 2 * pairStat x := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: channel_mean_mixed. -/
theorem channel_mean_mixed (θ : Parameters) (x : List Bool) :
    mean (channel θ x) mixedStat = attenuation θ *
      (growth θ * mixedStat x + (1 - θ.survival) * signStat x) := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: channel_mean_length_sq. -/
theorem channel_mean_length_sq (θ : Parameters) (x : List Bool) :
    mean (channel θ x) (fun y => lengthStat y ^ 2) =
      growth θ ^ 2 * lengthStat x ^ 2 + offspringVariance θ * lengthStat x := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: pathGrowth_append. -/
theorem pathGrowth_append (first second : List Parameters) :
    pathGrowth (first ++ second) = pathGrowth first * pathGrowth second := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: pathAttenuation_append. -/
theorem pathAttenuation_append (first second : List Parameters) :
    pathAttenuation (first ++ second) =
      pathAttenuation first * pathAttenuation second := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: pathIntercept_append. -/
theorem pathIntercept_append (first second : List Parameters) :
    pathIntercept (first ++ second) =
      pathGrowth second * pathIntercept first + pathIntercept second := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: along_mean_length. -/
theorem along_mean_length (path : List Parameters) (x : List Bool) :
    mean (along path x) lengthStat = pathGrowth path * lengthStat x := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: along_mean_sign. -/
theorem along_mean_sign (path : List Parameters) (x : List Bool) :
    mean (along path x) signStat = pathAttenuation path * signStat x := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: along_mean_pair. -/
theorem along_mean_pair (path : List Parameters) (x : List Bool) :
    mean (along path x) pairStat = pathAttenuation path ^ 2 * pairStat x := by
  sorry

end

section

open IndelMoments.Tree

/-- Literal edge channels, conditional count regressions, and path composition: along_mean_mixed. -/
theorem along_mean_mixed (path : List Parameters) (x : List Bool) :
    mean (along path x) mixedStat = pathAttenuation path *
      (pathGrowth path * mixedStat x + pathIntercept path * signStat x) := by
  sorry

end

section

open IndelMoments.Tree

/-- Uniform conditional sequence law and finite fourth moments: uniform_site. -/
theorem uniform_site (θ : Parameters) (f : List Bool → ℝ) :
    mean (bernoulliLaw (1 / 2)) (fun x => mean (siteLaw θ x) f) =
      mean (offspringLaw θ) (fun n => mean (uniformString n) f) := by
  sorry

end

section

open IndelMoments.Tree

/-- Uniform conditional sequence law and finite fourth moments: uniform_channel. -/
theorem uniform_channel (θ : Parameters) (n : ℕ) (f : List Bool → ℝ) :
    mean (uniformString n) (fun x => mean (channel θ x) f) =
      mean (lengthChannel θ n) (fun m => mean (uniformString m) f) := by
  sorry

end

section

open IndelMoments.Tree

/-- Uniform conditional sequence law and finite fourth moments: uniform_along. -/
theorem uniform_along (path : List Parameters) (n : ℕ) (f : List Bool → ℝ) :
    mean (rootedPath path n) f =
      mean (lengthAlong path n) (fun m => mean (uniformString m) f) := by
  sorry

end

section

open IndelMoments.Tree

/-- Uniform conditional sequence law and finite fourth moments: uniform_mean_sign_sq. -/
theorem uniform_mean_sign_sq (n : ℕ) :
    mean (uniformString n) (fun x => signStat x ^ 2) = n := by
  sorry

end

section

open IndelMoments.Tree

/-- Uniform conditional sequence law and finite fourth moments: uniform_mean_sign_fourth. -/
theorem uniform_mean_sign_fourth (n : ℕ) :
    mean (uniformString n) (fun x => signStat x ^ 4) = 3 * (n : ℝ) ^ 2 - 2 * n := by
  sorry

end

section

open IndelMoments.Tree

/-- Uniform conditional sequence law and finite fourth moments: uniform_mean_pair_sq. -/
theorem uniform_mean_pair_sq (n : ℕ) :
    mean (uniformString n) (fun x => pairStat x ^ 2) =
      ((n : ℝ) ^ 2 - n) / 2 := by
  sorry

end

section

open IndelMoments.Tree

/-- Complete generated-tree law and exact marginalization to an ancestral fork: generate_valid. -/
theorem generate_valid (t : Evolution) (ht : t.Valid) (x : List Bool) :
    Valid (generate t x) := by
  sorry

end

section

open IndelMoments.Tree

/-- Complete generated-tree law and exact marginalization to an ancestral fork: tip_marginal. -/
theorem tip_marginal {t : Evolution} (route : TipRoute t) (ht : t.Valid)
    (x : List Bool) (f : List Bool → ℝ) :
    mean (generate t x) (fun observed => f (tipValue route observed)) =
      mean (along (tipPath route) x) f := by
  sorry

end

section

open IndelMoments.Tree

/-- Complete generated-tree law and exact marginalization to an ancestral fork: fork_association. -/
theorem fork_association (t u v : Evolution) (x : List Bool)
    (f : Observation t → Observation u → Observation v → ℝ) :
    mean (generate (.fork t (.fork u v)) x)
      (fun observed => f observed.1 observed.2.1 observed.2.2) =
    mean (generate (.fork (.fork t u) v) x)
      (fun observed => f observed.1.1 observed.1.2 observed.2) := by
  sorry

end

section

open IndelMoments.Tree

/-- Complete generated-tree law and exact marginalization to an ancestral fork: context_marginal. -/
theorem context_marginal (context : TreeContext) (t : Evolution)
    (ht : (plug context t).Valid) (x : List Bool) (f : Observation t → ℝ) :
    mean (generate (plug context t) x) (fun observed => f (focusValue context observed)) =
      mean (along (contextPath context) x) (fun z => mean (generate t z) f) := by
  sorry

end

section

open IndelMoments.Tree

/-- Complete generated-tree law and exact marginalization to an ancestral fork: tree_pair_marginal. -/
theorem tree_pair_marginal (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (ht : (plug context (.fork t u)).Valid) (x : List Bool)
    (f : List Bool → List Bool → ℝ) :
    mean (generate (plug context (.fork t u)) x) (fun observed =>
      let focused := focusValue context observed
      f (tipValue left focused.1) (tipValue right focused.2)) =
      mean (forkLaw (contextPath context) (tipPath left) (tipPath right) x)
        (fun observed => f observed.1 observed.2) := by
  sorry

end

section

open IndelMoments.Tree

/-- Complete generated-tree law and exact marginalization to an ancestral fork: tree_pair_random_root. -/
theorem tree_pair_random_root (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (ht : (plug context (.fork t u)).Valid) (root : Law (List Bool))
    (f : List Bool → List Bool → ℝ) :
    mean (bind root (generate (plug context (.fork t u)))) (fun observed =>
      let focused := focusValue context observed
      f (tipValue left focused.1) (tipValue right focused.2)) =
      mean (bind root (forkLaw (contextPath context) (tipPath left) (tipPath right)))
        (fun observed => f observed.1 observed.2) := by
  sorry

end

section

open IndelMoments.Tree

/-- Complete generated-tree law and exact marginalization to an ancestral fork: random_tree_valid. -/
theorem random_tree_valid (t : Evolution) (ht : t.Valid) (root : Law (List Bool))
    (hroot : Valid root) : Valid (bind root (generate t)) := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: fork_factorization. -/
theorem fork_factorization (trunk left right : List Parameters) (m : ℕ)
    (f g : List Bool → ℝ) :
    forkMoment trunk left right m f g =
      mean (rootedPath trunk m) (fun z =>
        mean (along left z) f * mean (along right z) g) := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: fork_sign_moment. -/
theorem fork_sign_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m signStat signStat =
      nodeMean trunk m * pathAttenuation left * pathAttenuation right := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: fork_pair_moment. -/
theorem fork_pair_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m pairStat pairStat =
      ((nodeSecond trunk m - nodeMean trunk m) / 2) *
        pathAttenuation left ^ 2 * pathAttenuation right ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: fork_length_moment. -/
theorem fork_length_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m lengthStat lengthStat =
      nodeSecond trunk m * pathGrowth left * pathGrowth right := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: fork_mixed_moment. -/
theorem fork_mixed_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m mixedStat signStat =
      pathAttenuation left * pathAttenuation right *
        (pathGrowth left * nodeSecond trunk m + pathIntercept left * nodeMean trunk m) := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: fork_left_length. -/
theorem fork_left_length (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m lengthStat (fun _ => 1) =
      pathGrowth left * nodeMean trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: fork_right_length. -/
theorem fork_right_length (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m (fun _ => 1) lengthStat =
      pathGrowth right * nodeMean trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: tree_observed_fork_moment. -/
theorem tree_observed_fork_moment (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (ht : (plug context (.fork t u)).Valid) (m : ℕ)
    (f g : List Bool → ℝ) :
    mean (bind (uniformString m) (generate (plug context (.fork t u))))
      (fun observed =>
        let focused := focusValue context observed
        f (tipValue left focused.1) * g (tipValue right focused.2)) =
      forkMoment (contextPath context) (tipPath left) (tipPath right) m f g := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: node_mean_formula. -/
theorem node_mean_formula (trunk : List Parameters) (m : ℕ) :
    nodeMean trunk m = (m : ℝ) * pathGrowth trunk := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: node_mean_step. -/
theorem node_mean_step (trunk : List Parameters) (θ : Parameters) (m : ℕ) :
    nodeMean (trunk ++ [θ]) m = growth θ * nodeMean trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: node_second_step. -/
theorem node_second_step (trunk : List Parameters) (θ : Parameters) (m : ℕ) :
    nodeSecond (trunk ++ [θ]) m =
      growth θ ^ 2 * nodeSecond trunk m + offspringVariance θ * nodeMean trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual two-tip population moments and ancestral length propagation: node_variance_step. -/
theorem node_variance_step (trunk : List Parameters) (θ : Parameters) (m : ℕ) :
    nodeVariance (trunk ++ [θ]) m =
      growth θ ^ 2 * nodeVariance trunk m + offspringVariance θ * nodeMean trunk m := by
  sorry

end

section

open IndelMoments.TreeTopology IndelMoments.TreeTopology.Hierarchy

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: exists_pairAncestor. -/
theorem exists_pairAncestor (H : Hierarchy α) (a b : α) :
    ∃ C, H.IsPairAncestor a b C := by
  sorry

end

section

open IndelMoments.TreeTopology IndelMoments.TreeTopology.Hierarchy

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: pairAncestor_spec. -/
theorem pairAncestor_spec (H : Hierarchy α) (a b : α) :
    H.IsPairAncestor a b (H.pairAncestor a b) := by
  sorry

end

section

open IndelMoments.TreeTopology IndelMoments.TreeTopology.Hierarchy

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: cluster_pair_witness. -/
theorem cluster_pair_witness (H : Hierarchy α) {C : Finset α}
    (hC : C ∈ H.clusters) (hcard : 2 ≤ C.card) :
    ∃ a b : α, a ≠ b ∧ H.pairAncestor a b = C := by
  sorry

end

section

open IndelMoments.TreeTopology

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: thresholdCluster_eq. -/
theorem thresholdCluster_eq (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) {C : Finset α}
    (hC : C ∈ H.clusters) (hcard : 2 ≤ C.card) {a : α} (ha : a ∈ C) :
    thresholdCluster (H.cophenetic height) a (height C) = C := by
  sorry

end

section

open IndelMoments.TreeTopology

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: recoverHierarchy_exact. -/
theorem recoverHierarchy_exact (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) :
    recoverHierarchy (H.cophenetic height) = H.clusters := by
  sorry

end

section

open IndelMoments.TreeTopology

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: hierarchy_identified. -/
theorem hierarchy_identified (H K : Hierarchy α)
    {h k : Finset α → β} (hH : H.InternalHeights h) (hK : K.InternalHeights k)
    (hR : ∀ a b : α, a ≠ b → H.cophenetic h a b = K.cophenetic k a b) :
    H.clusters = K.clusters := by
  sorry

end

section

open IndelMoments.TreeTopology

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: root_height_is_min. -/
theorem root_height_is_min (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) (hsize : 2 ≤ Fintype.card α) :
    (∀ a b : α, a ≠ b → height Finset.univ ≤ H.cophenetic height a b) ∧
      ∃ a b : α, a ≠ b ∧ H.cophenetic height a b = height Finset.univ := by
  sorry

end

section

open IndelMoments.TreeTopology

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: same_root_branch_iff. -/
theorem same_root_branch_iff (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) (hsize : 2 ≤ Fintype.card α) (a b : α) :
    (a = b ∨ height Finset.univ < H.cophenetic height a b) ↔
      ∃ C ∈ H.clusters, C ≠ Finset.univ ∧ a ∈ C ∧ b ∈ C := by
  sorry

end

section

open IndelMoments.TreeTopology

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- Arbitrary finite rooted hierarchy reconstruction from cophenetic heights: root_branch_equivalence. -/
theorem root_branch_equivalence (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) (hsize : 2 ≤ Fintype.card α) :
    Equivalence (fun a b : α => a = b ∨
      height Finset.univ < H.cophenetic height a b) := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: normalized_length_covariance_inverse. -/
theorem normalized_length_covariance_inverse (m v si sj : ℝ)
    (hm : m ≠ 0) (hi : si ≠ 0) (hj : sj ≠ 0) :
    normalizedLengthCovariance (si * m) (sj * m) (si * sj * (v + m ^ 2)) =
      v / m ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: ancestral_mean_inverse. -/
theorem ancestral_mean_inverse (m v si sj ai aj : ℝ)
    (hm : m ≠ 0) (hsi : si ≠ 0) (hsj : sj ≠ 0)
    (hai : ai ≠ 0) (haj : aj ≠ 0) :
    ancestralMeanFromMoments (si * m) (sj * m)
      (si * sj * (v + m ^ 2)) (ai * aj * m)
      ((ai * aj) ^ 2 * (v + m ^ 2 - m) / 2) = m := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: path_intercept_inverse. -/
theorem path_intercept_inverse (m v si ai aj b : ℝ)
    (hm : m ≠ 0) (hai : ai ≠ 0) (haj : aj ≠ 0) :
    pathInterceptFromMoments (si * m) (v / m ^ 2) (ai * aj * m)
      (ai * aj * (si * (v + m ^ 2) + b * m)) = b := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: pendant_survival_inverse. -/
theorem pendant_survival_inverse (m p : ℝ) (hm : m ≠ 0) :
    edgeSurvivalFromMoments m m (1 - p) 0 = p := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: internal_survival_inverse. -/
theorem internal_survival_inverse (mv g p b : ℝ)
    (hm : mv ≠ 0) (hg : g ≠ 0) :
    edgeSurvivalFromMoments mv (g * mv) (g * (1 - p) + b) b = p := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: edge_insertion_inverse. -/
theorem edge_insertion_inverse (mw p u : ℝ) (hm : mw ≠ 0) :
    edgeInsertionFromMoments mw ((p + u) * mw) p = u := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: normalized_variance_increment. -/
theorem normalized_variance_increment (m v s w : ℝ) (hm : m ≠ 0) (hs : s ≠ 0) :
    (s ^ 2 * v + w * m) / (s * m) ^ 2 =
      v / m ^ 2 + w / (s ^ 2 * m) := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: normalized_variance_strict. -/
theorem normalized_variance_strict (m v s w : ℝ)
    (hm : 0 < m) (hs : 0 < s) (hw : 0 < w) :
    v / m ^ 2 < (s ^ 2 * v + w * m) / (s * m) ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: recovered_substitution_product. -/
theorem recovered_substitution_product (m p rho : ℝ)
    (hm : m ≠ 0) (hp : p ≠ 0) :
    substitutionProductFromMoments m (m * (p * rho)) p = rho := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: corrected_substitution_square. -/
theorem corrected_substitution_square (m si sj pi pj ri rj : ℝ)
    (hm : m ≠ 0) (hsi : si ≠ 0) (hsj : sj ≠ 0)
    (hpi : pi ≠ 0) (hpj : pj ≠ 0) :
    substitutionSquareFromMoments (si * m) (sj * m)
      ((pi * ri) * (pj * rj) * m) (si * sj) (pi * pj) = (ri * rj) ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: attenuation_distance_product. -/
theorem attenuation_distance_product {ι : Type*} (E : Finset ι) (rho : ι → ℝ)
    (hr : ∀ e ∈ E, 0 < rho e) :
    attenuationDistance (∏ e ∈ E, rho e) = ∑ e ∈ E, attenuationDistance (rho e) := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: pendant_correlation_square. -/
theorem pendant_correlation_square (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b) * (a * c) / (b * c) = a ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: internal_correlation_square. -/
theorem internal_correlation_square (a b c d r : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a * r * c) * (b * r * d) / ((a * b) * (c * d)) = r ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: positive_correlation_square_injective. -/
theorem positive_correlation_square_injective (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  sorry

end

section

open IndelMoments.Tree

open scoped BigOperators

/-- Algebraic inverse, indel correction, and additive substitution lengths: binary_root_product_gauge. -/
theorem binary_root_product_gauge (a b a' b' left right : ℝ)
    (h : a * b = a' * b') : left * a * b * right = left * a' * b' * right := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: fork_relative_variance_recovered. -/
theorem fork_relative_variance_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkRelativeVariance trunk left right m = nodeVariance trunk m / nodeMean trunk m ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: fork_ancestral_mean_recovered. -/
theorem fork_ancestral_mean_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkAncestorMean trunk left right m = nodeMean trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: fork_intercept_recovered. -/
theorem fork_intercept_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkIntercept trunk left right m = pathIntercept left := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: root_length_recovered. -/
theorem root_length_recovered (left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (hl : PathPositive left) (hr : PathPositive right) :
    forkAncestorMean [] left right m = (m : ℝ) := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: node_relative_variance_strict. -/
theorem node_relative_variance_strict (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive)
    (hv : 0 < offspringVariance θ) :
    nodeVariance trunk m / nodeMean trunk m ^ 2 <
      nodeVariance (trunk ++ [θ]) m / nodeMean (trunk ++ [θ]) m ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_pendant_survival. -/
theorem observed_pendant_survival (trunk right : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hr : PathPositive right)
    (hθ : θ.Positive) :
    1 - forkIntercept trunk [θ] right m = θ.survival := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_pendant_insertion. -/
theorem observed_pendant_insertion (trunk right : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hr : PathPositive right)
    (hθ : θ.Positive) :
    edgeInsertionFromMoments (forkAncestorMean trunk [θ] right m)
      (forkMoment trunk [θ] right m lengthStat (fun _ => 1))
      (1 - forkIntercept trunk [θ] right m) = θ.insertion := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_internal_survival. -/
theorem observed_internal_survival (trunk down inside outside : List Parameters)
    (θ : Parameters) (m : ℕ) (hm : 0 < m) (ht : PathPositive trunk)
    (hd : PathPositive down) (hi : PathPositive inside) (ho : PathPositive outside)
    (hθ : θ.Positive) :
    edgeSurvivalFromMoments
      (forkAncestorMean (trunk ++ [θ]) down inside m)
      (forkMoment (trunk ++ [θ]) down inside m lengthStat (fun _ => 1))
      (forkIntercept trunk (θ :: down) outside m)
      (forkIntercept (trunk ++ [θ]) down inside m) = θ.survival := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_internal_insertion. -/
theorem observed_internal_insertion (trunk down inside outside : List Parameters)
    (θ : Parameters) (m : ℕ) (hm : 0 < m) (ht : PathPositive trunk)
    (hd : PathPositive down) (hi : PathPositive inside) (ho : PathPositive outside)
    (hθ : θ.Positive) :
    edgeInsertionFromMoments
      (forkAncestorMean trunk (θ :: down) outside m)
      (forkAncestorMean (trunk ++ [θ]) down inside m) θ.survival = θ.insertion := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_internal_insertion_from_recovered_survival. -/
theorem observed_internal_insertion_from_recovered_survival
    (trunk down inside outside : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hd : PathPositive down)
    (hi : PathPositive inside) (ho : PathPositive outside) (hθ : θ.Positive) :
    edgeInsertionFromMoments
      (forkAncestorMean trunk (θ :: down) outside m)
      (forkAncestorMean (trunk ++ [θ]) down inside m)
      (edgeSurvivalFromMoments
        (forkAncestorMean (trunk ++ [θ]) down inside m)
        (forkMoment (trunk ++ [θ]) down inside m lengthStat (fun _ => 1))
        (forkIntercept trunk (θ :: down) outside m)
        (forkIntercept (trunk ++ [θ]) down inside m)) = θ.insertion := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_pure_correlation. -/
theorem observed_pure_correlation (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkPureCorrelation trunk left right m = pathCorrelation left * pathCorrelation right := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: path_substitution_distance. -/
theorem path_substitution_distance (path : List Parameters) (hp : PathPositive path) :
    attenuationDistance (pathCorrelation path) = pathSubstitutionDistance path := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_substitution_distance. -/
theorem observed_substitution_distance (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    attenuationDistance (forkPureCorrelation trunk left right m) =
      pathSubstitutionDistance left + pathSubstitutionDistance right := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_tree_ancestor_mean. -/
theorem observed_tree_ancestor_mean (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    ancestralMeanFromMoments
      (observedTreeMoment context left right m lengthStat (fun _ => 1))
      (observedTreeMoment context left right m (fun _ => 1) lengthStat)
      (observedTreeMoment context left right m lengthStat lengthStat)
      (observedTreeMoment context left right m signStat signStat)
      (observedTreeMoment context left right m pairStat pairStat) =
      nodeMean (contextPath context) m := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree observable recovery, unknown root length, and corrected metric: observed_tree_substitution_distance. -/
theorem observed_tree_substitution_distance (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    attenuationDistance
      (substitutionProductFromMoments
        (ancestralMeanFromMoments
          (observedTreeMoment context left right m lengthStat (fun _ => 1))
          (observedTreeMoment context left right m (fun _ => 1) lengthStat)
          (observedTreeMoment context left right m lengthStat lengthStat)
          (observedTreeMoment context left right m signStat signStat)
          (observedTreeMoment context left right m pairStat pairStat))
        (observedTreeMoment context left right m signStat signStat)
        (pathSurvival (tipPath left) * pathSurvival (tipPath right))) =
      pathSubstitutionDistance (tipPath left) + pathSubstitutionDistance (tipPath right) := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree population moments: observed_tree_relative_variance. -/
theorem observed_tree_relative_variance (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    normalizedLengthCovariance
      (observedTreeMoment context left right m lengthStat (fun _ => 1))
      (observedTreeMoment context left right m (fun _ => 1) lengthStat)
      (observedTreeMoment context left right m lengthStat lengthStat) =
      nodeVariance (contextPath context) m / nodeMean (contextPath context) m ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

/-- Actual generated-tree population moments: observed_tree_path_intercept. -/
theorem observed_tree_path_intercept (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    pathInterceptFromMoments
      (observedTreeMoment context left right m lengthStat (fun _ => 1))
      (normalizedLengthCovariance
        (observedTreeMoment context left right m lengthStat (fun _ => 1))
        (observedTreeMoment context left right m (fun _ => 1) lengthStat)
        (observedTreeMoment context left right m lengthStat lengthStat))
      (observedTreeMoment context left right m signStat signStat)
      (observedTreeMoment context left right m mixedStat signStat) =
      pathIntercept (tipPath left) := by
  sorry

end

section

open IndelMoments.Tree

/-- Normalized ancestral variance along every nonempty positive-variance extension: node_relative_variance_strict_extension. -/
theorem node_relative_variance_strict_extension
    (trunk extension : List Parameters) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive trunk) (he : PathPositive extension)
    (hv : ∀ θ ∈ extension, 0 < offspringVariance θ) (hne : extension ≠ []) :
    nodeVariance trunk m / nodeMean trunk m ^ 2 <
      nodeVariance (trunk ++ extension) m / nodeMean (trunk ++ extension) m ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: tipValue_liftRoute. -/
theorem tipValue_liftRoute (context : TreeContext) {t : Evolution}
    (route : TipRoute t) (observed : Observation (plug context t)) :
    tipValue (liftRoute context route) observed =
      tipValue route (focusValue context observed) := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: placed_pair_moment. -/
theorem placed_pair_moment {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (f g : List Bool → ℝ) :
    routeMoment first second m f g =
      forkMoment trunk (tipPath placement.left) (tipPath placement.right) m f g := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: placed_relative_variance. -/
theorem placed_relative_variance {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive trunk) :
    routeRelativeVariance first second m = nodeVariance trunk m / nodeMean trunk m ^ 2 := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: routeMoment_swap. -/
theorem routeMoment_swap {t : Evolution} (first second : TipRoute t)
    (m : ℕ) (f g : List Bool → ℝ) :
    routeMoment first second m f g = routeMoment second first m g f := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: routeRelativeVariance_symmetric. -/
theorem routeRelativeVariance_symmetric {t : Evolution}
    (first second : TipRoute t) (m : ℕ) :
    routeRelativeVariance first second m = routeRelativeVariance second first m := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: placed_heights_strict. -/
theorem placed_heights_strict {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (m : ℕ) (hm : 0 < m) :
    H.InternalHeights (placedHeight placement m) := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: observed_covariance_is_cophenetic. -/
theorem observed_covariance_is_cophenetic {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    treeCovarianceMatrix leaf m = H.cophenetic (placedHeight placement m) := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Actual generated-tree covariance and rooted hierarchy recovery with structural placement: recoverHierarchy_from_actual_tree. -/
theorem recoverHierarchy_from_actual_tree {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    recoverHierarchy (treeCovarianceMatrix leaf m) = H.clusters := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem offspringVariance_nonneg (θ : Parameters) (hθ : θ.Valid) :
    0 ≤ offspringVariance θ := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem zero_offspringVariance_iff (θ : Parameters) (hθ : θ.Positive) :
    offspringVariance θ = 0 ↔
      θ.survival = 1 ∧ (θ.insertion = 0 ∨ θ.insertion = 1) := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem pure_coefficients (θ : Parameters) (hθ : PureIndel θ) :
    growth θ = 1 ∧ offspringVariance θ = 0 := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem pure_path_coefficients (path : List Parameters) (hp : PurePath path) :
    pathGrowth path = 1 ∧ pathIntercept path = 0 ∧ pathSurvival path = 1 := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem node_pure_step (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hθ : PureIndel θ) :
    nodeMean (trunk ++ [θ]) m = nodeMean trunk m ∧
      nodeVariance (trunk ++ [θ]) m = nodeVariance trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem node_pure_extension (trunk extension : List Parameters) (m : ℕ)
    (he : PurePath extension) :
    nodeMean (trunk ++ extension) m = nodeMean trunk m ∧
      nodeVariance (trunk ++ extension) m = nodeVariance trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_pure_step (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hθ : PureIndel θ) : nodeLabel (trunk ++ [θ]) m = nodeLabel trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_step_lt_of_not_pure (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive)
    (hpure : ¬ PureIndel θ) : nodeLabel trunk m < nodeLabel (trunk ++ [θ]) m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_step_le (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive) :
    nodeLabel trunk m ≤ nodeLabel (trunk ++ [θ]) m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_step_eq_iff (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive) :
    nodeLabel (trunk ++ [θ]) m = nodeLabel trunk m ↔ PureIndel θ := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_step_lt_iff (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive) :
    nodeLabel trunk m < nodeLabel (trunk ++ [θ]) m ↔ ¬ PureIndel θ := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_extension_le (trunk extension : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (he : PathPositive extension) :
    nodeLabel trunk m ≤ nodeLabel (trunk ++ extension) m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_extension_lt (trunk extension : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (he : PathPositive extension)
    (hactive : ∃ θ ∈ extension, ¬ PureIndel θ) :
    nodeLabel trunk m < nodeLabel (trunk ++ extension) m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem nodeLabel_extension_eq_iff (trunk extension : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (he : PathPositive extension) :
    nodeLabel (trunk ++ extension) m = nodeLabel trunk m ↔ PurePath extension := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem pathSurvival_append (first second : List Parameters) :
    pathSurvival (first ++ second) = pathSurvival first * pathSurvival second := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem pure_prefix_intercept (pure down : List Parameters) (hp : PurePath pure) :
    pathIntercept (pure ++ down) = pathIntercept down := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem pure_suffix_intercept (up pure : List Parameters) (hp : PurePath pure) :
    pathIntercept (up ++ pure) = pathIntercept up := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem pure_component_observed_label (trunk pure left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hp : PathPositive pure)
    (hl : PathPositive left) (hr : PathPositive right) (hpure : PurePath pure) :
    toLex (forkRelativeVariance (trunk ++ pure) left right m,
      forkAncestorMean (trunk ++ pure) left right m) = nodeLabel trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem pure_component_observed_intercept (trunk pure left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hp : PathPositive pure)
    (hl : PathPositive left) (hr : PathPositive right) (hpure : PurePath pure) :
    forkIntercept (trunk ++ pure) left right m = pathIntercept (pure ++ left) := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem single_active_profiles (before after : List Parameters) (θ : Parameters)
    (hb : PurePath before) (ha : PurePath after) :
    pathGrowth (before ++ θ :: after) = growth θ ∧
      pathIntercept (before ++ θ :: after) = 1 - θ.survival ∧
      pathSurvival (before ++ θ :: after) = θ.survival := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem node_mean_append_path (trunk path : List Parameters) (m : ℕ) :
    nodeMean (trunk ++ path) m = pathGrowth path * nodeMean trunk m := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem observed_quotient_edge_survival
    (trunk before after down inside outside : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hb : PathPositive before)
    (ha : PathPositive after) (hd : PathPositive down) (hi : PathPositive inside)
    (ho : PathPositive outside) (hθ : θ.Positive)
    (hbPure : PurePath before) (haPure : PurePath after) :
    let bridge := before ++ θ :: after
    edgeSurvivalFromMoments
      (forkAncestorMean (trunk ++ bridge) down inside m)
      (forkMoment (trunk ++ bridge) down inside m lengthStat (fun _ => 1))
      (forkIntercept trunk (bridge ++ down) outside m)
      (forkIntercept (trunk ++ bridge) down inside m) = θ.survival := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem observed_quotient_edge_insertion
    (trunk before after down inside outside : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hb : PathPositive before)
    (ha : PathPositive after) (hd : PathPositive down) (hi : PathPositive inside)
    (ho : PathPositive outside) (hθ : θ.Positive)
    (hbPure : PurePath before) (haPure : PurePath after) :
    let bridge := before ++ θ :: after
    edgeInsertionFromMoments
      (forkAncestorMean trunk (bridge ++ down) outside m)
      (forkAncestorMean (trunk ++ bridge) down inside m)
      (edgeSurvivalFromMoments
        (forkAncestorMean (trunk ++ bridge) down inside m)
        (forkMoment (trunk ++ bridge) down inside m lengthStat (fun _ => 1))
        (forkIntercept trunk (bridge ++ down) outside m)
        (forkIntercept (trunk ++ bridge) down inside m)) = θ.insertion := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem erasePure_cons (θ : Parameters) (rest : List Parameters) :
    erasePure (θ :: rest) =
      if PureIndel θ then erasePure rest else θ :: erasePure rest := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem erasePure_profiles (path : List Parameters) :
    pathGrowth (erasePure path) = pathGrowth path ∧
      pathIntercept (erasePure path) = pathIntercept path ∧
      pathSurvival (erasePure path) = pathSurvival path := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem quotient_pure_correlation_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    quotientPureCorrelation trunk left right m =
      pathCorrelation left * pathCorrelation right := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem quotient_substitution_distance_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    attenuationDistance (quotientPureCorrelation trunk left right m) =
      pathSubstitutionDistance left + pathSubstitutionDistance right := by
  sorry

end

section

open IndelMoments.Tree

/-- Lemma 5 and Propositions 7-8: pure-edge classification, quotient indel inverses and original substitution correction. -/
theorem actual_tree_quotient_substitution_distance (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    attenuationDistance
      (substitutionProductFromMoments
        (ancestralMeanFromMoments
          (observedTreeMoment context left right m lengthStat (fun _ => 1))
          (observedTreeMoment context left right m (fun _ => 1) lengthStat)
          (observedTreeMoment context left right m lengthStat lengthStat)
          (observedTreeMoment context left right m signStat signStat)
          (observedTreeMoment context left right m pairStat pairStat))
        (observedTreeMoment context left right m signStat signStat)
        (pathSurvival (erasePure (tipPath left)) *
          pathSurvival (erasePure (tipPath right)))) =
      pathSubstitutionDistance (tipPath left) + pathSubstitutionDistance (tipPath right) := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem placed_ancestor_mean {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive trunk) :
    routeAncestorMean first second m = nodeMean trunk m := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem placed_lex_label {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive trunk) :
    routeLexLabel first second m = nodeLabel trunk m := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem routeAncestorMean_symmetric {t : Evolution}
    (first second : TipRoute t) (m : ℕ) :
    routeAncestorMean first second m = routeAncestorMean second first m := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem routeLexLabel_symmetric {t : Evolution}
    (first second : TipRoute t) (m : ℕ) :
    routeLexLabel first second m = routeLexLabel second first m := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem quotient_placed_lex_label {t : Evolution} {first second : TipRoute t}
    {representative : List Parameters}
    (placement : QuotientPairPlacement t first second representative)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive representative) :
    routeLexLabel first second m = nodeLabel representative m := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem placed_lex_heights_strict {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (m : ℕ) (hm : 0 < m) :
    H.InternalHeights (placedLexHeight placement m) := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem observed_lex_is_cophenetic {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    treeLexMatrix leaf m = H.cophenetic (placedLexHeight placement m) := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem recover_quotient_from_actual_tree {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    recoverHierarchy (treeLexMatrix leaf m) = H.clusters := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem nodeLabel_root (m : ℕ) : nodeLabel [] m = toLex (0, (m : ℝ)) := by
  sorry

end

section

open IndelMoments.Tree

open IndelMoments.TreeTopology

/-- Theorem 6: actual-joint-law lexicographic quotient hierarchy. -/
theorem quotient_root_label_is_min {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m)
    (hsize : 2 ≤ Fintype.card α) :
    (∀ a b : α, a ≠ b → toLex (0, (m : ℝ)) ≤ treeLexMatrix leaf m a b) ∧
      ∃ a b : α, a ≠ b ∧ treeLexMatrix leaf m a b = toLex (0, (m : ℝ)) := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem edgeNormalizedCorrelation_pos (θ : Parameters) (hθ : θ.Positive) :
    0 < edgeNormalizedCorrelation θ := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem edgeNormalizedCorrelation_le_one (θ : Parameters) (hθ : θ.Positive) :
    edgeNormalizedCorrelation θ ≤ 1 := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem edgeNormalizedCorrelation_eq_one_iff (θ : Parameters) (hθ : θ.Positive) :
    edgeNormalizedCorrelation θ = 1 ↔
      θ.survival = 1 ∧ θ.insertion = 0 ∧ θ.correlation = 1 := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem pathNormalizedCorrelation_formula (path : List Parameters) :
    pathNormalizedCorrelation path = pathAttenuation path ^ 2 / pathGrowth path := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem pathNormalizedCorrelation_pos (path : List Parameters) (hp : PathPositive path) :
    0 < pathNormalizedCorrelation path := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem pathNormalizedCorrelation_le_one (path : List Parameters) (hp : PathPositive path) :
    pathNormalizedCorrelation path ≤ 1 := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem normalized_sign_factorization (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    normalizedSignMoment trunk left right m =
      pathNormalizedCorrelation left * pathNormalizedCorrelation right := by
  sorry

end

section

open IndelMoments.Tree

/-- Proposition 9: actual normalized sign metric and identity-edge boundary. -/
theorem actual_tree_normalized_sign_factorization (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    (observedTreeMoment context left right m signStat signStat) ^ 2 /
      (observedTreeMoment context left right m lengthStat (fun _ => 1) *
        observedTreeMoment context left right m (fun _ => 1) lengthStat) =
      pathNormalizedCorrelation (tipPath left) * pathNormalizedCorrelation (tipPath right) := by
  sorry

end

end

end IndelMomentsChallenge
