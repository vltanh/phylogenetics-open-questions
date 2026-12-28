import PenaltySelection.Defs

open scoped BigOperators
open PenaltySelection

noncomputable section

namespace PenaltySelectionChallenge

theorem centroid_identity {N b : ℕ} [NeZero N] (x : Fits N b) (c : Branch b) :
    (∑ i, squaredDist (x i) c) / (N : ℝ) =
      siteVariance x + squaredDist (centroid x) c := by
  sorry

theorem separated_profile {N b : ℕ} [NeZero N] (M η : ℝ) (hη : 0 ≤ η)
    (B : Set (Branch b)) (hB : ∀ x ∈ B, cube M x)
    (q : Fin N → Branch b → ℝ) (hb : ∀ i u, q i u ≤ 1)
    (hpos : ∀ i, ∃ u ∈ B, 0 < q i u) :
    sSup {z | ∃ x, valid B q x ∧ z = plScore η q x} =
      sSup {z | ∃ c, cube M c ∧ z = profileValue B η q c} := by
  sorry

theorem same_pattern_fit {N b : ℕ} [NeZero N] (η : ℝ) (hη : 0 < η)
    (B : Set (Branch b)) (q : Fin N → Branch b → ℝ)
    (x : Fits N b) (hx : valid B q x)
    (hmax : ∀ y, valid B q y → plScore η q y ≤ plScore η q x)
    (i j : Fin N) (hij : q i = q j) :
    x i = x j := by
  sorry

theorem jc_transition_rounding (p p' h : ℝ) (hp : 0 ≤ p)
    (hdelta : p' - p ∈ Set.Icc (0 : ℝ) h) (hmax : p' ≤ 3 / 4)
    (a b : Fin 4) :
    jcEntry p a b ≤ (1 + 4 * h) * jcEntry p' a b := by
  sorry

theorem variance_after_rounding {N b : ℕ} [NeZero N] (M h : ℝ)
    (x y : Fits N b) (hx : ∀ i, cube M (x i)) (hy : ∀ i, cube M (y i))
    (hround : ∀ i j, y i j - x i j ∈ Set.Icc (0 : ℝ) h) :
    siteVariance y ≤ siteVariance x + (b : ℝ) * M * h := by
  sorry

theorem grid_comparison {N b : ℕ} [NeZero N] (M η h : ℝ)
    (hη : 0 ≤ η) (hh : 0 ≤ h) (q : Fin N → Branch b → ℝ)
    (x y : Fits N b) (hx : ∀ i, cube M (x i)) (hy : ∀ i, cube M (y i))
    (hround : ∀ i j, y i j - x i j ∈ Set.Icc (0 : ℝ) h)
    (hlog : ∀ i, Real.log (q i (x i)) - (b : ℝ) * Real.log (1 + 4 * h) ≤
      Real.log (q i (y i)))
    (c : Branch b) (hc : ∀ e, |c e - centroid y e| ≤ h / 2) :
    plScore η q x ≤ jointScore η q c y +
      (b : ℝ) * (Real.log (1 + 4 * h) + η * (M * h + h^2 / 4)) := by
  sorry

theorem predictive_probability {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {N : ℕ} [NeZero N] (q : Fin N → Ω → ℝ) (hq : ∀ i, pmf (q i))
    (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    pmf (predictive q ε) ∧ ∀ x, ε / (Fintype.card Ω : ℝ) ≤ predictive q ε x := by
  sorry

theorem empirical_pair_coverage {Ω : Type} [Fintype Ω] [Nonempty Ω] {n A : ℕ}
    (hn : 2 ≤ n) (hA : 2 ≤ A) (p : Ω → ℝ) (hp : pmf p)
    (q : Fin A → Ω → ℝ) (hq : ∀ a, pmf (q a))
    (B α : ℝ) (hB : 0 ≤ B) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfloor : ∀ a w, Real.exp (-B) ≤ q a w) :
    1 - α ≤ iidMass (n := n) p (fun x =>
      covered (risk p ∘ q)
        (fun a b => sampleMean (pairLoss q a b) x) (pairRadius q α B x)) := by
  sorry

theorem retention_regret {A : ℕ} (r : Fin A → ℝ) (d h : Fin A → Fin A → ℝ)
    (hc : covered r d h) (aBest : Fin A) (hBest : ∀ b, r aBest ≤ r b) :
    retained d h aBest ∧ ∀ a, retained d h a → a ≠ aBest →
      r a - r aBest ≤ 2 * h a aBest := by
  sorry

theorem quartet_character_formula (s t : Split) (v : Branch 5)
    (hv : cube (3 / 4) v) :
    expected (quartetLaw s v) (character t) =
      if s = t then pendant v else pendant v * fidelity (v 4) := by
  sorry

theorem quartet_separation {m n : ℕ}
    (s t : Split) (hst : s ≠ t)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (hp : pmf p) (hq : pmf q)
    (u : Fin m → Branch 5) (v : Fin n → Branch 5)
    (hu : ∀ i, cube (3 / 4) (u i)) (hv : ∀ i, cube (3 / 4) (v i))
    (hpositive : ∀ x, 0 < mixture q t v x) :
    let Δ := ∑ i, p i * pendant (u i) * (1 - fidelity (u i 4))
    Δ / 4 ≤ totalVariation (mixture p s u) (mixture q t v) ∧
      Δ^2 / 8 ≤ kl (mixture p s u) (mixture q t v) := by
  sorry

theorem exclude_wrong_topology {A : ℕ} (r : Fin A → ℝ) (d h : Fin A → Fin A → ℝ)
    (hc : covered r d h) (s : Fin A → Split) (sTrue : Split)
    (a j : Fin A) (hwrong : s a ≠ sTrue) (Δ κ : ℝ)
    (hgap : s a ≠ sTrue → Δ^2 / 8 - κ ≤ r a - r j)
    (hradius : 2 * h a j < Δ^2 / 8 - κ) (hne : a ≠ j) :
    ¬ retained d h a := by
  sorry

end PenaltySelectionChallenge
