import Mathlib

open scoped BigOperators

namespace ForwardBounds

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

end ForwardBounds
