module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace HeterotachyAlignment

abbrev Leaf := Fin 4
abbrev Pattern (α : Type) := Leaf → α
abbrev Alignment := Finset (Finset Leaf)

structure QuartetModel (α : Type) [Fintype α] where
  alphabet_size : 2 ≤ Fintype.card α
  freq : α → ℝ
  freq_pos : ∀ a, 0 < freq a
  freq_sum : ∑ a, freq a = 1
  inner : ℝ
  inner_pos : 0 < inner
  inner_lt_one : inner < 1
  pendant : Leaf → ℝ
  delta : Leaf → ℝ
  delta_pos : ∀ i, 0 < delta i
  pendant_lower : ∀ i, 0 < pendant i - delta i
  pendant_upper : ∀ i, pendant i + delta i < 1

def centered {α : Type} [DecidableEq α] (pi : α → ℝ) (a b : α) : ℝ :=
  (if a = b then 1 else 0) - pi b

def kernel {α : Type} [DecidableEq α] (pi : α → ℝ) (u : ℝ) (a b : α) : ℝ :=
  pi b + u * centered pi a b

def parentState {α : Type} (a b : α) (i : Leaf) : α :=
  if i.val < 2 then a else b

def bitSign (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform independent signs on leaves 0,1,2; leaf 3 enforces the given parity. -/
def pendantSign (σ : ℝ) (z : Fin 3 → Bool) (i : Leaf) : ℝ :=
  if h : i.val < 3 then bitSign (z ⟨i.val, h⟩)
  else σ * ∏ j, bitSign (z j)

noncomputable def emission {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (u : Leaf → ℝ) (S : Finset Leaf) (x : Pattern α) : ℝ :=
  ∑ a, ∑ b, M.freq a * kernel M.freq M.inner a b *
    ∏ i ∈ S, kernel M.freq (u i) (parentState a b i) (x i)

noncomputable def baseline {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (S : Finset Leaf) (x : Pattern α) : ℝ :=
  emission M M.pendant S x

noncomputable def mixed {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (S : Finset Leaf) (x : Pattern α) : ℝ :=
  (∑ z : Fin 3 → Bool, emission M
    (fun i => M.pendant i + M.delta i * pendantSign σ z i) S x) / 8

noncomputable def interaction {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (x : Pattern α) : ℝ :=
  (∏ i, M.delta i) *
    ∑ a, ∑ b, M.freq a * kernel M.freq M.inner a b *
      ∏ i, centered M.freq (parentState a b i) (x i)

def IsPartition (P : Alignment) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧
  ∀ i : Leaf, ∃! S : Finset Leaf, S ∈ P ∧ i ∈ S

def allHomologous : Alignment := {Finset.univ}

structure AlignmentPrior where
  mass : Alignment → ℝ
  nonnegative : ∀ P, 0 ≤ mass P
  mass_sum : ∑ P, mass P = 1
  valid : ∀ P, 0 < mass P → IsPartition P
  positive_full : 0 < mass allHomologous
  positive_other : ∃ P, P ≠ allHomologous ∧ 0 < mass P

noncomputable def odds {α : Type} (prior : AlignmentPrior)
    (model : Finset Leaf → Pattern α → ℝ) (x : Pattern α) : ℝ :=
  (prior.mass allHomologous * model Finset.univ x) /
    ∑ P ∈ Finset.univ.erase allHomologous, prior.mass P * ∏ S ∈ P, model S x

noncomputable def posteriorOfFull {α : Type} (prior : AlignmentPrior)
    (model : Finset Leaf → Pattern α → ℝ) (x : Pattern α) : ℝ :=
  odds prior model x / (1 + odds prior model x)

noncomputable def singletonLikelihood {α : Type} [Fintype α] (M : QuartetModel α)
    (x : Pattern α) : ℝ :=
  ∏ i, M.freq (x i)

noncomputable def fullPosterior (prior full onlySingletons : ℝ) : ℝ :=
  prior * full / (prior * full + (1 - prior) * onlySingletons)

/-- The singleton alignment has four columns of weight one. -/
def weightedPrefersFull (prior full onlySingletons : ℝ) : Prop :=
  4 * (1 - fullPosterior prior full onlySingletons) < 4 * fullPosterior prior full onlySingletons

noncomputable def risk {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (prior : ℝ) (decodeFull : Pattern α → Prop) : ℝ := by
  classical
  exact ∑ x, if decodeFull x then (1 - prior) * singletonLikelihood M x
    else prior * mixed M 1 Finset.univ x

end HeterotachyAlignment

namespace HeterotachyAlignmentChallenge

open HeterotachyAlignment

/-- Theorem 1, every proper leaf subset has the same law. -/
theorem proper_marginals {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (S : Finset Leaf) (hS : S ≠ Finset.univ)
    (x : Pattern α) :
    mixed M σ S x = baseline M S x := by
  sorry

/-- Theorem 1, the full pattern has only the fourth-order interaction term. -/
theorem full_interaction {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x : Pattern α) :
    mixed M σ Finset.univ x = baseline M Finset.univ x + σ * interaction M x := by
  sorry

/-- Theorem 1, the interaction for a constant pattern is strictly positive. -/
theorem constant_interaction_pos {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    0 < interaction M (fun _ => b) := by
  sorry

/-- Theorem 2, posterior odds shift by the full-column likelihood ratio. -/
theorem odds_multiplier {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (prior : AlignmentPrior) (x : Pattern α) :
    odds prior (mixed M σ) x / odds prior (baseline M) x =
      mixed M σ Finset.univ x / baseline M Finset.univ x := by
  sorry

/-- Theorem 2, the three posterior probabilities are strictly ordered at constant data. -/
theorem constant_posterior_order {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (prior : AlignmentPrior) (b : α) :
    posteriorOfFull prior (mixed M (-1)) (fun _ => b) <
      posteriorOfFull prior (baseline M) (fun _ => b) ∧
    posteriorOfFull prior (baseline M) (fun _ => b) <
      posteriorOfFull prior (mixed M 1) (fun _ => b) := by
  sorry

/-- Theorem 3, a strict prior interval reverses decoding and increases true risk. -/
theorem decoding_reversal_and_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) (prior : ℝ)
    (hlo : M.freq b ^ 4 /
        (M.freq b ^ 4 + mixed M 1 Finset.univ (fun _ => b)) < prior)
    (hhi : prior <
      M.freq b ^ 4 / (M.freq b ^ 4 + baseline M Finset.univ (fun _ => b))) :
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    ¬ homogeneous (fun _ => b) ∧ correct (fun _ => b) ∧
      prior * mixed M 1 Finset.univ (fun _ => b) - (1 - prior) * M.freq b ^ 4 ≤
        risk M prior homogeneous - risk M prior correct := by
  sorry

/-- Theorem 3, explicit loss lower bound at the midpoint in likelihood. -/
theorem midpoint_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    let p := baseline M Finset.univ (fun _ => b)
    let d := mixed M 1 Finset.univ (fun _ => b) - p
    let v := M.freq b ^ 4
    let prior := v / (v + p + d / 2)
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    prior * d / 2 ≤ risk M prior homogeneous - risk M prior correct := by
  sorry

end HeterotachyAlignmentChallenge
