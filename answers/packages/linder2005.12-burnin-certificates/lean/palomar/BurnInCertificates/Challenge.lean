module

public import Mathlib

open scoped Classical

@[expose] public section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace BurnInCertificatesChallenge

def isLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def normalize {X : Type*} [Fintype X] (p : X → ℝ) (x : X) : ℝ :=
  p x / ∑ y, p y

def tv {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def push {X : Type*} [Fintype X] (p : X → ℝ) (k : X → X → ℝ) (y : X) : ℝ :=
  ∑ x, p x * k x y

def stepList {X : Type*} [Fintype X] (k : X → X → ℝ)
    (p : X → ℝ) : ℕ → X → ℝ
  | 0 => p
  | n+1 => push (stepList k p n) k

def moment {X : Type*} [Fintype X] (prior l : X → ℝ) : ℝ := ∑ x, prior x * l x

def cellProposal {X : Type*} [Fintype X] (prior upper : X → ℝ) (y : X) : ℝ :=
  prior y * upper y / moment prior upper

def posterior {X : Type*} [Fintype X] (prior likelihood : X → ℝ) (y : X) : ℝ :=
  prior y * likelihood y / moment prior likelihood

def markStep {X : Type*} [Fintype X] (prior likelihood upper : X → ℝ)
    (jump : ℝ) (y : X) : ℝ :=
  jump * cellProposal prior upper y * (likelihood y / upper y)

/-- Histories are stored in reverse chronological order. -/
def survivalMass {X : Type*} (alive : List X → X → ℝ) : List X → ℝ
  | [] => 1
  | x :: hist => survivalMass alive hist * alive hist x

def accumulatedBudget {X : Type*} (risk : List X → ℝ) : List X → ℝ
  | [] => 1
  | _ :: hist => accumulatedBudget risk hist * (1 - risk hist)

def histories {X : Type*} {n : ℕ} (f : Fin n → X) : List X :=
  (List.ofFn f).reverse

def firstMarkMass {X : Type*} [Fintype X] (alive marked : List X → X → ℝ)
    (allowed : List X → Prop) (m : ℕ) (y : X) : ℝ :=
  ∑ n ∈ Finset.range m, ∑ f : Fin n → X,
    let hist := histories f
    if allowed hist then survivalMass alive hist * marked hist y else 0

def crossingFailureMass {X : Type*} [Fintype X] (alive : List X → X → ℝ)
    (risk : List X → ℝ) (δ : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, ∑ f : Fin (n+1) → X,
    let hist := histories f
    if accumulatedBudget risk hist ≤ δ ∧ δ < accumulatedBudget risk hist.tail
    then survivalMass alive hist else 0

def commonComponent {X : Type*} (target : X → ℝ) (retained : X → X → ℝ)
    (α : ℝ) (x y : X) : ℝ := α * target y + (1-α) * retained x y

def restrictedLaw {X : Type*} [Fintype X] (p : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  normalize (fun y => if y ∈ A then p y else 0) x

abbrev Nucleotide := Fin 4

def jc (z : ℝ) (a b : Nucleotide) : ℝ :=
  if a = b then (1+3*z)/4 else (1-z)/4

def pairProbability (v : ℝ) (a b : Nucleotide) : ℝ := jc v a b / 4

def pointMass {X : Type*} (x y : X) : ℝ := if x = y then 1 else 0

def mhStep {X : Type*} [Fintype X] (w : X → ℝ) (q : X → X → ℝ) (x y : X) : ℝ :=
  if x = y then 1 - ∑ z, if z = x then 0 else q x z * min 1 (w z / w x)
  else q x y * min 1 (w y / w x)

theorem envelope_mark
    {X : Type*} [Fintype X] (prior likelihood upper : X → ℝ)
    (hp : isLaw prior) (hZ : 0 < moment prior likelihood)
    (hU : ∀ x, 0 ≤ likelihood x ∧ likelihood x ≤ upper x ∧ 0 < upper x)
    (jump : ℝ) (x y : X) (hx : 0 < likelihood x) :
    (likelihood y / upper y) ≤ min 1 ((likelihood y / upper y)/(likelihood x / upper x)) ∧
    markStep prior likelihood upper jump y =
      (jump * moment prior likelihood / moment prior upper) * posterior prior likelihood y := by
  sorry

theorem first_mark_posterior
    {X : Type*} [Fintype X] (target : X → ℝ) (htarget : isLaw target)
    (alive marked : List X → X → ℝ) (allowed : List X → Prop)
    (hazard : List X → ℝ) (hf : ∀ hist y, marked hist y = hazard hist * target y)
    (m : ℕ) (y : X) :
    firstMarkMass alive marked allowed m y =
      (∑ z, firstMarkMass alive marked allowed m z) * target y := by
  sorry

theorem adaptive_budget
    {X : Type*} [Fintype X] (alive : List X → X → ℝ) (risk : List X → ℝ)
    (hnonneg : ∀ hist x, 0 ≤ alive hist x)
    (hrisk : ∀ hist, 0 ≤ risk hist ∧ risk hist < 1)
    (hsurvival : ∀ hist, (∑ x, alive hist x) ≤ 1 - risk hist)
    (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) (m : ℕ) :
    crossingFailureMass alive risk δ m ≤ δ := by
  sorry

theorem deterministic_contraction
    {X : Type*} [Fintype X] (initial target : X → ℝ) (retained : X → X → ℝ)
    (hi : isLaw initial) (ht : isLaw target) (hk : ∀ x, isLaw (retained x))
    (hstationary : push target retained = target)
    (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (n : ℕ) :
    tv (stepList (commonComponent target retained α) initial n) target
      ≤ (1 - α)^n := by
  sorry

theorem region_error
    {X : Type*} [Fintype X] (joint : X → ℝ) (hnonneg : ∀ x, 0 ≤ joint x)
    (A : Finset X) (lower upper : ℝ) (hlower : 0 < lower)
    (hinside : lower ≤ ∑ x, if x ∈ A then joint x else 0)
    (houtside : (∑ x, if x ∈ A then 0 else joint x) ≤ upper) :
    tv (restrictedLaw joint A) (normalize joint) ≤ upper / (lower + upper) := by
  sorry

theorem jc_transition_bounds
    (z v lo hi : ℝ) (hlo : 0 ≤ lo ∧ lo ≤ z) (hhi : z ≤ hi ∧ hi ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (a b : Nucleotide) :
    tv (jc z a) (jc v a) = 3 / 4 * |z - v| ∧
    (pairProbability z a b ≤ if a = b then (1+3*hi)/16 else (1-lo)/16) := by
  sorry

theorem likelihood_coupling
    {Edge : Type*} [Fintype Edge] (x y : Edge → ℝ) (M : ℕ)
    (siteX siteY : Fin M → ℝ)
    (hunit : ∀ j, (0 ≤ siteX j ∧ siteX j ≤ 1) ∧ (0 ≤ siteY j ∧ siteY j ≤ 1))
    (hsite : ∀ j, |siteX j-siteY j| ≤ (3 / 4 : ℝ) * ∑ e, |x e-y e|) :
    |(∏ j, siteX j) - (∏ j, siteY j)| ≤ (3 / 4 : ℝ) * M * ∑ e, |x e-y e| := by
  sorry

theorem hidden_nni
    (q : Fin 15 → Fin 15 → ℝ) (hq : ∀ x, isLaw (q x))
    (hsymmetric : ∀ x y, q x y = q y x)
    (x y : Fin 15) (hne : x ≠ y) (hno : q x y = 0) (hloop : q x x = 0)
    (eps J : ℝ) (heps : 0 < eps ∧ eps < 1) (hJ : 1 < J) (m : ℕ) :
    let small := fun t => if t = x then (1 : ℝ) else eps
    let big := fun t => if t = x then (1 : ℝ) else if t = y then J else eps
    (∀ z, mhStep small q x z = mhStep big q x z) ∧
    tv (pointMass x) (normalize small) = 1 - 1/(1+14*eps) ∧
    (1 - eps)^m - 1/(1+J+13*eps) ≤
      tv (stepList (mhStep big q) (pointMass x) m) (normalize big) := by
  sorry

end BurnInCertificatesChallenge
