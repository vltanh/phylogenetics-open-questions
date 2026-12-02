module

public import TreeHMMSpacers.Main

/-! Wrappers for the unfinished library proofs. -/

@[expose] public section

namespace TreeHMMSpacersChallenge

open TreeHMMSpacers
open scoped BigOperators

/-- Theorem 1, normalization, reversibility and edge-time additivity. -/
theorem augmentedKernel
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (m : Model A C) (hm : m.Valid) :
    normalized (configurationStationary m) ∧
    (∀ s ≥ 0, (∀ x, normalized (configurationStep m s x)) ∧
      reversible (configurationStationary m) (configurationStep m s)) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → configurationStep m (s+t) =
      compose (configurationStep m s) (configurationStep m t)) := by
  exact TreeHMMSpacers.augmentedKernel m hm

/-- Theorem 1, the zero-length scaffold reduces to the leading TKF91 spacer. -/
theorem zeroScaffold
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    {k : ℕ} (m : Model A C) (t : Tree k)
    (hm : m.Valid) (ht : t.Valid) (hzero : m.length = LengthPrior.fixed 0)
    (w : LeafWords A k) :
    augmentedLeafMass m t readout w = spacerOnlyLeafMass m.leading t w := by
  exact TreeHMMSpacers.zeroScaffold m t hm ht hzero w

/-- Theorem 1, empty spacers remain empty at zero birth rate. -/
theorem noSpacerBirths
    {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (t : ℝ) (y : Word A)
    (hb : p.birth = 0) (hd : 0 < p.death) (ht : 0 ≤ t) :
    edge p t [] y = if y = [] then 1 else 0 := by
  exact TreeHMMSpacers.noSpacerBirths p t y hb hd ht

/-- Theorem 2, finite leaf machine, silent closure, and raw and classified likelihoods. -/
theorem finiteLeafHMM
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    {k : ℕ} (m : Model A C) (t : Tree k) (hm : m.Valid) (ht : t.Valid) :
    ∃ h : LeafHMM A C k, h.Matches m t := by
  exact TreeHMMSpacers.finiteLeafHMM m t hm ht

/-- Equation (1), factorization over the two signal rows and residue process. -/
theorem scaffoldFactor
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (c : ColumnClass A) (t : Tree k) (r r' : Fin k → Bool)
    (y : Fin k → Option A) (hc : c.Valid) (ht : t.Valid) :
    let atom : (Bool × Bool × A) → ℝ := fun (b,d,a) =>
      c.matchSignal.pi b * c.deleteSignal.pi d * c.residue.pi a
    let step : ℝ → (Bool × Bool × A) → (Bool × Bool × A) → ℝ :=
      fun s (b,d,a) (b',d',a') =>
        finiteStep c.matchSignal.generator s b b' *
        finiteStep c.deleteSignal.generator s d d' *
        finiteStep c.residue.generator s a a'
    let leafObs : (Bool × Bool × A) → Bool → Bool × Option A :=
      fun (b,d,a) track =>
        (if (if track then b else d) then !track else track, if track then some a else none)
    scaffoldEmission c t r r' y =
      evidenceTreeMass atom step t (fun i x => if leafObs x (r i) = (r' i,y i) then 1 else 0) := by
  exact TreeHMMSpacers.scaffoldFactor c t r r' y hc ht

/-- Lemma 1, stationary compression of a reversible transition. -/
theorem compressionIdentity
    {S R : Type} [Countable S] [DecidableEq R] (obs : S → R)
    (p : S → ℝ) (step : S → S → ℝ) (g : R → ℝ)
    (hp : normalized p) (hs : ∀ x, normalized (step x)) (hr : reversible p step)
    (hg : Summable (fun x => p x * (g (obs x))^2)) :
    let f : S → ℝ := g ∘ obs
    let compressed := observedTransition obs p step
    let direct := observedTransition obs p (compose step step)
    let residual : S → ℝ := fun x =>
      applyKernel step f x - observeProjection obs p (applyKernel step f) x
    inner p f (fun x => applyKernel direct g (obs x) -
      applyKernel (compose compressed compressed) g (obs x)) =
      inner p residual residual := by
  exact TreeHMMSpacers.compressionIdentity obs p step g hp hs hr hg

/-- Theorem 3, stationary raw-word nonadditivity at small positive times. -/
theorem observedNonadditivity
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (m : Model A C) (c d : C) (a b : A)
    (hm : m.Valid) (hm₂ : 0 < m.length.mass 2)
    (hcd : 0 < m.initial c * m.transition c d) (hab : a ≠ b)
    (ha₁ : 0 < (m.column c).residue.pi a) (ha₂ : 0 < (m.column d).residue.pi a)
    (hb₂ : 0 < (m.column d).residue.pi b)
    (hflip₁ : 0 < (m.column c).matchSignal.generator true false)
    (hflip₂ : 0 < (m.column c).matchSignal.generator false true) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
      rawStep m (2*s) ≠ compose (rawStep m s) (rawStep m s) := by
  exact TreeHMMSpacers.observedNonadditivity m c d a b hm hm₂ hcd hab ha₁ ha₂ hb₂ hflip₁ hflip₂

end TreeHMMSpacersChallenge
