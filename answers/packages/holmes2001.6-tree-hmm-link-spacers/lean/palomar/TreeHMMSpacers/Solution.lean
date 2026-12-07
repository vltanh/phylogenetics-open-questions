module

public import TreeHMMSpacers.Main

public section

open scoped BigOperators InnerProductSpace
open Filter Matrix TreeHMMSpacers

namespace TreeHMMSpacersChallenge

theorem noSpacerBirths
    {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (t : ℝ) (y : Word A)
    (hb : p.birth = 0) (_hd : 0 < p.death) (_ht : 0 ≤ t) :
    edge p t [] y = if y = [] then 1 else 0 := by
  exact TreeHMMSpacers.noSpacerBirths p t y hb _hd _ht

theorem zeroScaffold
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    {k : ℕ} (m : Model A C) (t : Tree k)
    (_hm : m.Valid) (_ht : t.Valid) (hzero : m.length = LengthPrior.fixed 0)
    (w : LeafWords A k) :
    augmentedLeafMass m t readout w = spacerOnlyLeafMass m.leading t w := by
  exact TreeHMMSpacers.zeroScaffold m t _hm _ht hzero w

theorem scaffoldFactor
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (c : ColumnClass A) (t : Tree k) (r r' : Fin k → Bool)
    (y : Fin k → Option A) (_hc : c.Valid) (ht : t.Valid) :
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
  exact TreeHMMSpacers.scaffoldFactor c t r r' y _hc ht

theorem silent_solution_exists_unique {I : Type} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ)
    (hQ : ∀ i j, Tendsto (fun n : ℕ => (Q ^ n) i j) atTop (nhds 0))
    (b : I → ℝ) : ∃! x, x = Q *ᵥ x + b := by
  exact TreeHMMSpacers.silent_solution_exists_unique Q hQ b

theorem projection_compression {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P S : H →ₗ[ℝ] H)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (hIdem : ∀ x, P (P x) = P x) (f : H) (hf : P f = f) :
    ⟪f, P (S (S f)) - P (S (P (S f)))⟫_ℝ = ‖S f - P (S f)‖ ^ 2 := by
  exact TreeHMMSpacers.projection_compression P S hP hS hIdem f hf

theorem two_site_compression_gap :
    observedTransition twoSiteWord twoSiteStationary (compose twoSiteStep twoSiteStep) 1 1 -
      compose (observedTransition twoSiteWord twoSiteStationary twoSiteStep)
        (observedTransition twoSiteWord twoSiteStationary twoSiteStep) 1 1 = (1 / 32 : ℝ) := by
  exact TreeHMMSpacers.two_site_compression_gap

end TreeHMMSpacersChallenge
