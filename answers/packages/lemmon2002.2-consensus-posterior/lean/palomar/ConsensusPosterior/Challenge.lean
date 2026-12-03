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

/-! Independent target statements: intentional holes follow. -/

namespace ConsensusPosteriorChallenge
open ConsensusPosterior

/-- Proposition 2.1. -/
theorem good_formula (x : ℝ) :
    goodLikelihood x = (1-x) * (4*x^4 + 3*x^3 + 7*x^2 + x + 1) / 256 := by
  sorry

/-- Proposition 2.1. -/
theorem bad_formula (x : ℝ) :
    badLikelihood x = (1-x)^2 * (4*x^3 + x^2 + 2*x + 1) / 256 := by
  sorry

/-- Proposition 2.1. -/
theorem likelihood_gap (x : ℝ) :
    goodLikelihood x - badLikelihood x = x^2 * (1-x) * (x^2+1) / 32 := by
  sorry

/-- Proposition 2.1. -/
theorem likelihood_order {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < badLikelihood x ∧ badLikelihood x < goodLikelihood x := by
  sorry

/-- Proposition 2.1. -/
theorem exact_likelihoods :
    goodLikelihood (1/2) = 31/4096 ∧ badLikelihood (1/2) = 11/4096 := by
  sorry

/-- Proposition 2.2. -/
theorem mean_transition_on {l u : ℝ} (hlu : l ≠ u) (a b : Base) :
    meanTransitionOn l u a b = transition ((l+u)/2) a b := by
  sorry

/-- Proposition 2.2. -/
theorem raw_box_evidence_eq (l u : ℝ) (s : Fin 4 → Base) :
    rawBoxEvidence l u s = boxEvidence l u s := by
  sorry

/-- Proposition 2.2. -/
theorem raw_box_eq_pruning {l u : ℝ} (hlu : l ≠ u) (s : Fin 4 → Base) :
    rawBoxEvidence l u s = pruning (fun _ => (l+u)/2) s := by
  sorry

/-- Proposition 2.2. -/
theorem raw_evidence_eq (s : Fin 4 → Base) : rawEvidence s = evidence s := by
  sorry

/-- Proposition 2.2. -/
theorem raw_integrated_posterior :
    rawEvidence splitPattern / (rawEvidence splitPattern + 2*rawEvidence crossPattern) = 31/53 := by
  sorry

/-- Proposition 2.2. -/
theorem posterior_between {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    1/3 < posterior0 x ∧ posterior0 x < 1 := by
  sorry

/-- Proposition 2.2. -/
theorem posterior_saturation_limit :
    Tendsto posterior0 (𝓝[>] (0:ℝ)) (𝓝 (1/3:ℝ)) := by
  sorry

/-- Theorem 3.1. -/
theorem kernel_sum {n : ℕ} (rate : State n → Fin n → ℝ) (x : State n) :
    ∑ y, kernel rate x y = 1 := by
  sorry

/-- Theorem 3.1. -/
theorem kernel_hit_bad {n : ℕ} (rate : State n → Fin n → ℝ)
    (x : State n) (a : Quartet) (ha : a ≠ 0) :
    expect (kernel rate x) (hit a) = hit a x := by
  sorry

/-- Theorem 3.1. -/
theorem kernel_drift {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (δ : ℝ)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i) (x : State n) :
    expect (kernel rate x) unsettled ≤ (1-δ)*unsettled x := by
  sorry

/-- Theorem 3.1. -/
theorem mixed_mass_bound {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (μ : State n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (t : ℕ) :
    0 ≤ expect (evolve rate μ t) mixed ∧
    expect (evolve rate μ t) mixed ≤ (1-δ)^t * expect μ unsettled := by
  sorry

/-- Theorem 3.1. -/
theorem absorption_limit {n : ℕ} (hn : 0 < n) (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (μ : State n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) :
    Tendsto (fun t => expect (evolve rate μ t) (hit 0)) atTop
      (𝓝 (1 - expect μ (hit 1) - expect μ (hit 2))) := by
  sorry

/-- Corollary 3.2. -/
theorem strict_terminal {n : ℕ} (hn : 0 < n)
    (q : Quartet → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Quartet) :
    Tendsto (fun t => expect (evolve strictRate (iid (n:=n) q) t) (hit a)) atTop
      (𝓝 (terminal q n a)) := by
  sorry

/-- Corollary 3.2. -/
theorem probability_terminal {n : ℕ} (hn : 0 < n)
    (q : Quartet → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Quartet) :
    Tendsto (fun t => expect (evolve probabilityRate (iid (n:=n) q) t) (hit a)) atTop
      (𝓝 (terminal q n a)) := by
  sorry

/-- Corollary 3.2. -/
theorem strict_tail {n : ℕ} (q : Quartet → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (t : ℕ) :
    expect (evolve strictRate (iid (n:=n) q) t) mixed ≤ (n:ℝ)*(1/2)^t := by
  sorry

/-- Proposition 3.3. -/
theorem pair_initial_formula : pairInitial = ![(5/9:ℝ), 2/9, 2/9] := by
  sorry

/-- Corollary 3.2. -/
theorem population_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1) :
    Tendsto (fun n => terminal q n 0) atTop (𝓝 1) := by
  sorry

/-- Theorem 4.1. -/
theorem total_variation_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1) :
    Tendsto (fun n => tv3 (terminal q n) exactPosterior) atTop (𝓝 (22/53:ℝ)) := by
  sorry

/-- Theorem 4.1. -/
theorem finite_error (n : ℕ) (hn : 2 ≤ n) :
    tv3 (terminal pairInitial n) exactPosterior = 22/53 - 2*(2/9:ℝ)^n := by
  sorry

/-- Theorem 4.1. -/
theorem error_increases (n : ℕ) (hn : 2 ≤ n) :
    tv3 (terminal pairInitial n) exactPosterior <
      tv3 (terminal pairInitial (n+1)) exactPosterior := by
  sorry

/-- Theorem 4.2. -/
theorem symmetric_tv_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n => tv3 (terminal q n) (symmetricPosterior p)) atTop (𝓝 (1-p)) := by
  sorry

/-- Theorem 4.2. -/
theorem saturation_error_limit :
    Tendsto (fun x : ℝ => 1-posterior0 x) (𝓝[>] (0:ℝ)) (𝓝 (2/3:ℝ)) := by
  sorry

end ConsensusPosteriorChallenge
