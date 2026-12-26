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
