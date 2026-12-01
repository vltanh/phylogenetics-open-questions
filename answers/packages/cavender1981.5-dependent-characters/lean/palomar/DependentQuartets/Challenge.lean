module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace DependentQuartets
open scoped BigOperators
abbrev Pattern := Fin 4 → Bool
inductive Evidence | neutral | truth | wrongA | wrongB deriving DecidableEq, Repr
def evidence (x : Pattern) : Evidence :=
  if x 0 = x 1 ∧ x 2 = x 3 ∧ x 0 ≠ x 2 then .truth else
  if x 0 = x 2 ∧ x 1 = x 3 ∧ x 0 ≠ x 1 then .wrongA else
  if x 0 = x 3 ∧ x 1 = x 2 ∧ x 0 ≠ x 1 then .wrongB else .neutral
def wrong (x : Pattern) : Bool := decide (evidence x = .wrongA ∨ evidence x = .wrongB)
def varies (x : Pattern) : Bool := decide (∃ i, x i ≠ x 0)
def twoState (p : ℝ) (bit : Bool) : ℝ := if bit then p else 1-p
def kernel (p «λ» : ℝ) (a b : Bool) : ℝ :=
  (if a=b then 1-«λ» else 0) + «λ»*twoState p b
def quartet (p : ℝ) (edge : Fin 5 → ℝ) (x : Pattern) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, twoState p a * kernel p (edge 0) a b *
    kernel p (edge 1) a (x 0) * kernel p (edge 2) a (x 1) *
    kernel p (edge 3) b (x 2) * kernel p (edge 4) b (x 3)
def eventMass (p : Pattern → ℝ) (hit : Pattern → Bool) : ℝ :=
  ∑ x : Pattern, if hit x then p x else 0
inductive Sampling | ordinary | variable deriving DecidableEq
def cap : Sampling → ℝ | .ordinary => 1/4 | .variable => 1/3
def witnessLaw (mode : Sampling) (q : ℝ) (x : Pattern) : ℝ :=
  let t := if mode = .ordinary then 2*q else q/(1-q)
  let m := if x 0=x 2 then (if x 0=x 1 then 1-t else t)/4 else 0
  if mode = .ordinary then m else if varies x then m/((1+t)/2) else 0
structure Block where
  b : ℕ
  positive : 0 < b
  q : ℝ
  pos : 0 ≤ q
  atMostOne : q ≤ 1
abbrev Outcome (B : Block) := Fin B.b → Pattern
def count (B : Block) (e : Evidence) (x : Outcome B) : ℕ :=
  (Finset.univ.filter (fun i => evidence (x i) = e)).card
structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  normalized : ∑ x, mass x = 1
inductive Experiment : List Block → Type
  | stop : Experiment []
  | step {tail} (B : Block) (law : Law (Outcome B)) (next : (x : Outcome B) → Experiment tail) :
      Experiment (B::tail)
def admissible : {bs : List Block} → Experiment bs → Prop
  | _, .stop => True
  | _, .step B law next =>
    (∀ i, (∑ x : Outcome B, if wrong (x i) then law.mass x else 0) ≤ B.q) ∧
    ∀ x, admissible (next x)
def fixedMarginal (mode : Sampling) : {bs : List Block} → Experiment bs → Prop
  | _, .stop => True
  | _, .step B law next =>
    (∀ i p, (∑ x : Outcome B, if x i = p then law.mass x else 0) = witnessLaw mode B.q p) ∧
    ∀ x, fixedMarginal mode (next x)
def rejection (k : ℕ) : {bs : List Block} → Experiment bs → ℕ → ℕ → ℕ → ℝ
  | _, .stop, t, a, b => if t+k ≤ max a b then 1 else 0
  | _, .step B law next, t, a, b => ∑ x : Outcome B, law.mass x *
    rejection k (next x) (t+count B .truth x) (a+count B .wrongA x) (b+count B .wrongB x)
def hull (B : Block) (f : ℕ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ a c : ℕ, a ≤ c ∧ c ≤ B.b ∧ ∃ θ ∈ Set.Icc (0:ℝ) 1,
    (1-θ)*a+θ*c=B.b*B.q ∧ v=(1-θ)*f a+θ*f c}
def bellman (k : ℕ) : List Block → ℕ → ℝ
  | [], s => if k ≤ s then 1 else 0
  | B::bs, s => hull B (fun d => bellman k bs (s+d))
def binMass (B : Block) (i : ℕ) : ℝ := B.b.choose i * B.q^i * (1-B.q)^(B.b-i)
def independentTail (k : ℕ) : List Block → ℕ → ℝ
  | [], s => if k ≤ s then 1 else 0
  | B::bs, s => ∑ i ∈ Finset.range (B.b+1), binMass B i * independentTail k bs (s+i)
def dominated : {bs : List Block} → Experiment bs → Prop
  | _, .stop => True
  | _, .step B law next => (∀ d : ℕ,
    (∑ x : Outcome B, if d ≤ count B .wrongA x + count B .wrongB x then law.mass x else 0) ≤
    ∑ i ∈ Finset.range (B.b+1), if d ≤ i then binMass B i else 0) ∧ ∀ x, dominated (next x)
def neighborJoint (q : ℝ) : ℝ := q^4 + 4*q^3*(1-q)/2 + 6*q^2*(1-q)^2/4
end DependentQuartets
-- END SHARED DEFINITIONS

namespace DependentQuartetsChallenge
open DependentQuartets
open scoped BigOperators

theorem ordinary_cap (p : ℝ) : p*(1-p) ≤ 1/4 := by sorry

theorem four_blocks (u : ℝ) (hu : 0 ≤ u) (hc : u ≤ 1/4) :
    4*u^2 ≤ u ∧ 3*(4*u^2) ≤ 2*u*(2-u) := by sorry

theorem site_bounds (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (edge : Fin 5 → ℝ)
    (he : ∀ i, edge i ∈ Set.Icc (0:ℝ) 1) :
    eventMass (quartet p edge) wrong ≤ p*(1-p) ∧
    3*eventMass (quartet p edge) wrong ≤ eventMass (quartet p edge) varies := by sorry

theorem witness_masses (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode) :
    eventMass (witnessLaw mode q) wrong=q ∧
    eventMass (witnessLaw mode q) (fun x => decide (evidence x = .truth ∨ evidence x = .wrongB))=0 ∧
    (∑ x : Pattern, witnessLaw mode q x)=1 := by sorry

theorem event_domination (t a b k : ℕ) (h : t+k ≤ max a b) : k ≤ a+b := by sorry

theorem interpolate_mean (a c μ : ℝ) (ha : a ≤ μ) (hc : μ ≤ c) (h : a < c) :
    let θ := (μ-a)/(c-a)
    θ ∈ Set.Icc (0:ℝ) 1 ∧ (1-θ)*a+θ*c=μ := by sorry

theorem sharp_module_test (mode : Sampling) (bs : List Block) (k : ℕ) (hk : 1 ≤ k)
    (caps : ∀ B ∈ bs, B.q ≤ cap mode) :
    (∀ X : Experiment bs, admissible X → rejection k X 0 0 0 ≤ bellman k bs 0) ∧
    ∃ X : Experiment bs, fixedMarginal mode X ∧ admissible X ∧ rejection k X 0 0 0 = bellman k bs 0 := by sorry

theorem classical_calibration (mode : Sampling) (bs : List Block) (k : ℕ) (hk : 1 ≤ k)
    (caps : ∀ B ∈ bs, B.q ≤ cap mode) :
    (∀ X : Experiment bs, dominated X → rejection k X 0 0 0 ≤ independentTail k bs 0) ∧
    ∃ X : Experiment bs, dominated X ∧ fixedMarginal mode X ∧
      rejection k X 0 0 0 = independentTail k bs 0 := by sorry

theorem neighboring_dependence (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    neighborJoint q=q^2+q^2*(1-q)^2/2 ∧ q^2<neighborJoint q := by sorry

theorem one_module (B : Block) (k : ℕ) (hk : 1≤k) (hb : k≤B.b) :
    bellman k [B] 0 = min 1 (B.b*B.q/k) := by sorry

end DependentQuartetsChallenge
