import Mathlib

open scoped BigOperators

namespace ForwardBoundsChallenge

variable {V A : Type*} [Fintype V] [Nonempty V] [Fintype A]

/-- Fixed profile with silent states summarized by next-emitter and end probabilities. -/
structure Profile (V A : Type*) [Fintype V] [Fintype A] where
  initial : V → ℝ
  nextEmitter : V → V → ℝ
  emission : V → A → ℝ
  finish : V → ℝ
  initial_nonneg : ∀ u, 0 ≤ initial u
  initial_total : ∑ u, initial u = 1
  next_nonneg : ∀ u v, 0 ≤ nextEmitter u v
  emission_nonneg : ∀ v a, 0 ≤ emission v a
  emission_total : ∀ v, ∑ a, emission v a ≤ 1
  finish_nonneg : ∀ u, 0 ≤ finish u
  next_finish_total : ∀ u, (∑ v, nextEmitter u v) + finish u ≤ 1

noncomputable def forwardStep (M : Profile V A) (f : V → ℝ) (a : A) (v : V) : ℝ :=
  M.emission v a * ∑ u, f u * M.nextEmitter u v

noncomputable def forward (M : Profile V A) (word : List A) : V → ℝ :=
  word.foldl (forwardStep M) M.initial

noncomputable def prefixMass (M : Profile V A) (word : List A) : ℝ :=
  ∑ u, forward M word u

noncomputable def likelihood (M : Profile V A) (word : List A) : ℝ :=
  ∑ u, forward M word u * M.finish u

noncomputable def score (M : Profile V A) (words : List (List A)) : ℝ :=
  (words.map (likelihood M)).prod

noncomputable def emissionCap (M : Profile V A) (a : A) : ℝ :=
  sSup (Set.range fun v => M.emission v a)

noncomputable def compositionBound (M : Profile V A) (words : List (List A)) : ℝ :=
  (words.map fun w => (w.map (emissionCap M)).prod).prod

noncomputable def meanLogOdds
    (M : Profile V A) (null : List A → ℝ) (words : List (List A)) : ℝ :=
  (words.map fun w => Real.log (likelihood M w / null w) / Real.log 2).sum /
    (words.length : ℝ)

/-- Each factor represents an edge (parent and next symbol) or a terminal prefix. -/
inductive Factor (A : Type*) where
  | edge (parent : List A) (letter : A)
  | terminal (word : List A)
  deriving DecidableEq

def traceFactors («prefix» : List A) : List A → List (Factor A)
  | [] => [.terminal «prefix»]
  | a :: tail => .edge «prefix» a :: traceFactors («prefix» ++ [a]) tail

def allFactors (words : List (List A)) : List (Factor A) :=
  words.flatMap (traceFactors [])

noncomputable def coarseFactor (M : Profile V A) : Factor A → ℝ
  | .edge _ a => emissionCap M a
  | .terminal _ => 1

noncomputable def exactFactor (M : Profile V A) : Factor A → ℝ
  | .edge u a => prefixMass M (u ++ [a]) / prefixMass M u
  | .terminal w => likelihood M w / prefixMass M w

def positivePrefixes (M : Profile V A) (words : List (List A)) : Prop :=
  ∀ w ∈ words, ∀ p, (∃ suffix, p ++ suffix = w) → 0 < prefixMass M p

/-- Product over repeated factors, equivalently one factor raised to its trie multiplicity. -/
noncomputable def bound
    (M : Profile V A) [DecidableEq A] (words : List (List A)) (seen : Finset (Factor A)) : ℝ :=
  ((allFactors words).map fun k =>
    if k ∈ seen then exactFactor M k else coarseFactor M k).prod

noncomputable def exactDecision (candidate incumbent : ℝ) (tiesChooseCandidate : Bool) : Bool := by
  classical
  exact decide (incumbent < candidate ∨
    (candidate = incumbent ∧ tiesChooseCandidate = true))

noncomputable def certDecision
    (candidate upper incumbent : ℝ) (tiesChooseCandidate : Bool) : Bool := by
  classical
  exact if upper < incumbent then false else exactDecision candidate incumbent tiesChooseCandidate

/-- The deterministic update incorporates retained bests, global tie rules and the draw. -/
def trace {S R I : Type*} (update : S → (I → Bool) → R → S) (draws : ℕ → R)
    (choice : S → I → Bool) (s : S) : ℕ → S
  | 0 => s
  | n + 1 =>
    let before := trace update draws choice s n
    update before (choice before) (draws n)

end ForwardBoundsChallenge

open scoped BigOperators

namespace ForwardBoundsChallenge

variable {V A : Type*} [Fintype V] [Nonempty V] [Fintype A]

/-- Eq. (5) and the product give the same weak order on positive scores. -/
theorem log_odds_order
    (M M' : Profile V A) (null : List A → ℝ) (words : List (List A))
    (hne : words ≠ [])
    (hnull : ∀ w ∈ words, 0 < null w)
    (hf : ∀ w ∈ words, 0 < likelihood M w)
    (hf' : ∀ w ∈ words, 0 < likelihood M' w) :
    meanLogOdds M null words ≤ meanLogOdds M' null words ↔
      score M words ≤ score M' words := by
  sorry

/-- The two substochastic Forward inequalities used in Theorem 1. -/
theorem prefix_and_terminal_bounds (M : Profile V A) (w : List A) (a : A) :
    0 ≤ prefixMass M w ∧
      prefixMass M (w ++ [a]) ≤ emissionCap M a * prefixMass M w ∧
      0 ≤ likelihood M w ∧ likelihood M w ≤ prefixMass M w := by
  sorry

/-- The first stage bounds the score even when some relevant mass vanishes. -/
theorem initial_bound (M : Profile V A) (words : List (List A)) :
    0 ≤ score M words ∧ score M words ≤ compositionBound M words := by
  sorry

/-- With positive denominators each refined bound is safe and monotonically tightens. -/
theorem refinement (M : Profile V A) [DecidableEq A] (words : List (List A))
    (hpos : positivePrefixes M words) (seen more : Finset (Factor A))
    (hincl : seen ⊆ more) :
    bound M words ∅ = compositionBound M words ∧
      score M words ≤ bound M words more ∧ bound M words more ≤ bound M words seen ∧
      bound M words (allFactors words).toFinset = score M words := by
  sorry

/-- Refinement at one key uses a power equal to the number of occurrences in the trie. -/
theorem one_update (M : Profile V A) [DecidableEq A] (words : List (List A))
    (seen : Finset (Factor A)) (k : Factor A) (hk : k ∉ seen)
    (hcoarse : 0 < coarseFactor M k) :
    bound M words (insert k seen) = bound M words seen *
      (exactFactor M k / coarseFactor M k) ^ (allFactors words).count k := by
  sorry

/-- A zero reached prefix or terminal makes the complete score zero. -/
theorem zero_certificate (M : Profile V A) (words : List (List A))
    (w p : List A) (hw : w ∈ words) (hp : ∃ suffix, p ++ suffix = w)
    (hz : prefixMass M p = 0 ∨ likelihood M w = 0) :
    score M words = 0 := by
  sorry

/-- A strict bound rejection preserves the decision, including arbitrary fixed ties. -/
theorem certified_decision (candidate upper incumbent : ℝ) (ties : Bool)
    (hsafe : candidate ≤ upper) :
    certDecision candidate upper incumbent ties = exactDecision candidate incumbent ties := by
  sorry

/-- Theorem 2, using a common state update for best selection, movement and breeding. -/
theorem same_search_trace {S R I : Type*} (update : S → (I → Bool) → R → S)
    (draws : ℕ → R) (candidate upper incumbent : S → I → ℝ) (ties : S → I → Bool)
    (hsafe : ∀ s i, candidate s i ≤ upper s i) (s : S) (n : ℕ) :
    trace update draws (fun q i => certDecision (candidate q i) (upper q i)
      (incumbent q i) (ties q i)) s n =
    trace update draws (fun q i => exactDecision (candidate q i)
      (incumbent q i) (ties q i)) s n := by
  sorry

/-- The displayed fixed-length comparison workload is rejected at the initial bound. -/
theorem composition_rejects_family (M : Profile V A) (a : A) (L : ℕ)
    (hL : 1 ≤ L) (hcap : emissionCap M a ≤ (1 : ℝ) / 4) :
    compositionBound M [List.replicate L a] < ((3 : ℝ) / 4) ^ L := by
  sorry

end ForwardBoundsChallenge
