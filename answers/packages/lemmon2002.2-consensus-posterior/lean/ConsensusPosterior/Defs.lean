import Mathlib

/-! Definitions shared verbatim with the independent Palomar challenge. -/
noncomputable section
open scoped BigOperators Topology
open Filter

namespace ConsensusPosterior

abbrev Quartet := Fin 3
abbrev Base := Fin 4
abbrev State (n : ℕ) := Fin n → Quartet

def transition (x : ℝ) (a b : Base) : ℝ :=
  if a = b then (1 + 3 * x) / 4 else (1 - x) / 4

/-- Two ancestral vertices joined by edge 0; the four pendant edges are 1,...,4. -/
def pruning (e : Fin 5 → ℝ) (s : Fin 4 → Base) : ℝ :=
  ∑ a : Base, ∑ b : Base,
    (1 / 4 : ℝ) * transition (e 0) a b *
      transition (e 1) a (s 0) * transition (e 2) a (s 1) *
      transition (e 3) b (s 2) * transition (e 4) b (s 3)

def treeKernel (k0 k1 k2 k3 k4 : Base → Base → ℝ) (s : Fin 4 → Base) : ℝ :=
  ∑ a : Base, ∑ b : Base,
    (1/4:ℝ) * k0 a b * k1 a (s 0) * k2 a (s 1) * k3 b (s 2) * k4 b (s 3)

/-- Full iterated integral of the actual tree-pruning probability. -/
def rawEvidence (s : Fin 4 → Base) : ℝ :=
  ∫ x0 in (0:ℝ)..1, ∫ x1 in (0:ℝ)..1, ∫ x2 in (0:ℝ)..1,
    ∫ x3 in (0:ℝ)..1, ∫ x4 in (0:ℝ)..1,
      pruning ![x0,x1,x2,x3,x4] s

def averageOn (l u : ℝ) (f : ℝ → ℝ) : ℝ := (u-l)⁻¹ * ∫ x in l..u, f x

/-- Actual iterated normalized uniform-prior integrals, for every nonempty box. -/
def rawBoxEvidence (l u : ℝ) (s : Fin 4 → Base) : ℝ :=
  averageOn l u (fun x0 => averageOn l u (fun x1 => averageOn l u (fun x2 =>
    averageOn l u (fun x3 => averageOn l u (fun x4 =>
      pruning ![x0,x1,x2,x3,x4] s)))))

def splitPattern : Fin 4 → Base := ![0, 0, 1, 1]
def crossPattern : Fin 4 → Base := ![0, 1, 0, 1]
def goodLikelihood (x : ℝ) := pruning (fun _ => x) splitPattern
def badLikelihood (x : ℝ) := pruning (fun _ => x) crossPattern

/-- The actual one-edge uniform-prior integral; endpoints have measure zero. -/
def meanTransition (a b : Base) : ℝ :=
  ∫ x in (0 : ℝ)..1, transition x a b

def meanTransitionOn (l u : ℝ) (a b : Base) : ℝ :=
  (u - l)⁻¹ * ∫ x in l..u, transition x a b

/-- One-site evidence after independent edge marginalization. -/
def evidence (s : Fin 4 → Base) : ℝ :=
  ∑ a : Base, ∑ b : Base,
    (1 / 4 : ℝ) * meanTransition a b *
      meanTransition a (s 0) * meanTransition a (s 1) *
      meanTransition b (s 2) * meanTransition b (s 3)

def boxEvidence (l u : ℝ) (s : Fin 4 → Base) : ℝ :=
  ∑ a : Base, ∑ b : Base,
    (1 / 4 : ℝ) * meanTransitionOn l u a b *
      meanTransitionOn l u a (s 0) * meanTransitionOn l u a (s 1) *
      meanTransitionOn l u b (s 2) * meanTransitionOn l u b (s 3)

def posterior0 (x : ℝ) : ℝ :=
  goodLikelihood x / (goodLikelihood x + 2 * badLikelihood x)

def mono {n : ℕ} (x : State n) : Prop := ∃ a : Quartet, x = fun _ => a

instance {n : ℕ} (x : State n) : Decidable (mono x) :=
  inferInstanceAs (Decidable (∃ a : Quartet, x = fun _ => a))

def hit {n : ℕ} (a : Quartet) (x : State n) : ℝ :=
  if x = (fun _ => a) then 1 else 0

def bad (a : Quartet) : ℝ := if a = 0 then 0 else 1
def badCount {n : ℕ} (x : State n) : ℝ := ∑ i, bad (x i)
def unsettled {n : ℕ} (x : State n) : ℝ := if mono x then 0 else badCount x
def mixed {n : ℕ} (x : State n) : ℝ := if mono x then 0 else 1

/-- After strict improvement selection, a proposal can only replace a bad label by 0. -/
def coordinate (r : ℝ) (a b : Quartet) : ℝ :=
  if a = 0 then (if b = 0 then 1 else 0)
  else if b = 0 then r else if b = a then 1 - r else 0

/-- One synchronous generation. A unanimous best-tree population is stopped. -/
def kernel {n : ℕ} (rate : State n → Fin n → ℝ) (x y : State n) : ℝ :=
  if mono x then (if y = x then 1 else 0)
  else ∏ i, coordinate (rate x i) (x i) (y i)

def strictRate {n : ℕ} (_ : State n) (_ : Fin n) : ℝ := 1 / 2

/-- Probability consensus: a topology's internal split is protected with its frequency. -/
def probabilityRate {n : ℕ} (x : State n) (i : Fin n) : ℝ :=
  (1 - ((Finset.univ.filter (fun j => x j = x i)).card : ℝ) / n) / 2

def expect {α : Type*} [Fintype α] (μ : α → ℝ) (f : α → ℝ) : ℝ := ∑ x, μ x * f x

def evolve {n : ℕ} (rate : State n → Fin n → ℝ) (μ : State n → ℝ) :
    ℕ → State n → ℝ
  | 0 => μ
  | t + 1 => fun y => ∑ x, evolve rate μ t x * kernel rate x y

def iid {n : ℕ} (q : Quartet → ℝ) (x : State n) : ℝ := ∏ i, q (x i)

def terminal (q : Quartet → ℝ) (n : ℕ) (a : Quartet) : ℝ :=
  if a = 0 then 1 - q 1 ^ n - q 2 ^ n else q a ^ n

def tv3 (p q : Quartet → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

def exactPosterior : Quartet → ℝ := ![31 / 53, 11 / 53, 11 / 53]
def symmetricPosterior (p : ℝ) : Quartet → ℝ := ![p, (1-p)/2, (1-p)/2]

def initialBest (a b : Quartet) : Quartet := if a=0 ∨ b=0 then 0 else a
def pairInitial (a : Quartet) : ℝ :=
  (∑ u : Quartet, ∑ v : Quartet, if initialBest u v = a then (1:ℝ) else 0) / 9

end ConsensusPosterior
