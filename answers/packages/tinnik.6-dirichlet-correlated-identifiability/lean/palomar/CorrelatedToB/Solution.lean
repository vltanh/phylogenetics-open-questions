import CorrelatedToB.Main

/-! Exact Challenge statements, discharged from the source proof modules. Uncompiled draft. -/

namespace CorrelatedToBChallenge
open CorrelatedToB
variable {σ : Type*}

/-- Lemma 1(1). -/
theorem draw_stochastic (γ ρ : ℝ) (hγ : UnitInterval γ) (hρ : UnitInterval ρ)
    (c₀ c₁ : ℕ) :
    0 ≤ draw γ ρ c₀ c₁ false ∧ 0 ≤ draw γ ρ c₀ c₁ true ∧
      draw γ ρ c₀ c₁ false + draw γ ρ c₀ c₁ true = 1 := by
  exact CorrelatedToB.draw_stochastic γ ρ hγ hρ c₀ c₁

/-- Lemma 1(2), exchangeability. -/
theorem route_permutation (γ ρ : ℝ) (hρ : UnitInterval ρ)
    {u v : List Bool} (h : u.Perm v) (c₀ c₁ : ℕ) :
    routeWeight γ ρ c₀ c₁ u = routeWeight γ ρ c₀ c₁ v := by
  exact CorrelatedToB.route_permutation γ ρ hρ h c₀ c₁

/-- Lemma 1(2), normalization. -/
theorem routing_completion_mass (γ ρ : ℝ) (hρ : UnitInterval ρ)
    (n c₀ c₁ : ℕ) : completionMass γ ρ c₀ c₁ n = 1 := by
  exact CorrelatedToB.routing_completion_mass γ ρ hρ n c₀ c₁

/-- Lemma 1(3), deterministic inheritance. -/
theorem routing_vertices (ρ : ℝ) (hρ : UnitInterval ρ) (w : List Bool) :
    (routeWeight 0 ρ 0 0 w = if w.all (fun b => !b) then 1 else 0) ∧
    (routeWeight 1 ρ 0 0 w = if w.all id then 1 else 0) := by
  exact CorrelatedToB.routing_vertices ρ hρ w

/-- Lemma 1(3), one lineage. -/
theorem single_lineage (γ ρ : ℝ) (b : Bool) :
    routeWeight γ ρ 0 0 [b] = base γ b := by
  exact CorrelatedToB.single_lineage γ ρ b

/-- Lemma 1(4), independent endpoint. -/
theorem independent_draw (γ : ℝ) (c₀ c₁ : ℕ) (b : Bool) :
    draw γ 0 c₀ c₁ b = base γ b := by
  exact CorrelatedToB.independent_draw γ c₀ c₁ b

/-- Lemma 1(4), common endpoint. -/
theorem common_pure_draw (γ : ℝ) (c : ℕ) (hc : 0 < c) :
    draw γ 1 c 0 false = 1 ∧ draw γ 1 c 0 true = 0 ∧
    draw γ 1 0 c false = 0 ∧ draw γ 1 0 c true = 1 := by
  exact CorrelatedToB.common_pure_draw γ c hc

/-- Proposition 2(1). -/
theorem program_polynomial (P : Program σ) (θ : σ → ℝ) :
    MvPolynomial.eval θ (polynomial P) = value θ P := by
  exact CorrelatedToB.program_polynomial P θ

/-- Proposition 2(2), probability bounds. -/
theorem program_unitInterval (P : Program σ) (hP : Valid P)
    (θ : σ → ℝ) (hθ : ∀ a, UnitInterval (θ a)) : UnitInterval (value θ P) := by
  exact CorrelatedToB.program_unitInterval P hP θ hθ

/-- Proposition 2(2), total mass. -/
theorem first_merger_mass (x : ℝ) (k : ℕ) :
    (if k.choose 2 = 0 then 1 else
      x ^ (k.choose 2) + (1 - x ^ (k.choose 2)) / (k.choose 2 : ℝ) *
        ∑ _j : Fin (k.choose 2), (1 : ℝ)) = 1 := by
  exact CorrelatedToB.first_merger_mass x k

/-- Proposition 2(3). -/
theorem one_lineage_program (a : σ) (ρ : ℝ) (L R : Program σ) (θ : σ → ℝ) :
    value θ (.route a ρ 0 0 L R) =
      (1 - θ a) * value θ L + θ a * value θ R := by
  exact CorrelatedToB.one_lineage_program a ρ L R θ

/-- Proposition 2(4). -/
theorem complementary_mergers (a b c d : Fin 4) (h : Distinct4 a b c d) :
    pairTopology a b = pairTopology c d := by
  exact CorrelatedToB.complementary_mergers a b c d h

/-- Lemma 3, unique bad mixture. -/
theorem unique_bad_mixing (a b q r s t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs₀ : 0 < s) (hs₁ : s < 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs : ¬ Noncut (cutMix a b q r s))
    (ht : ¬ Noncut (cutMix a b q r t)) : s = t := by
  exact CorrelatedToB.unique_bad_mixing a b q r s t ha hb hs₀ hs₁ ht₀ ht₁ hs ht

/-- Lemma 3, constructive gap. -/
theorem two_choice_gap (a b q r δ : ℝ) (hδ : 0 ≤ δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) :
    GapAtLeast (cutMix a b q r (1 / 3)) (δ / 3) ∨
      GapAtLeast (cutMix a b q r (2 / 3)) (δ / 3) := by
  exact CorrelatedToB.two_choice_gap a b q r δ hδ ha hb

/-- Lemma 4, cut excess. -/
theorem long_cut_excess (p q : ℝ) (hp : (3 / 4 : ℝ) ≤ p) (hp₁ : p ≤ 1)
    (hs : p + 2 * q = 1) : (5 / 8 : ℝ) ≤ p - q ∧ p - q ≤ 1 := by
  exact CorrelatedToB.long_cut_excess p q hp hp₁ hs

/-- Lemma 4, uniform gap. -/
theorem bounded_gap (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1) :
    GapAtLeast (cutMix a b q r (1 / 3)) (1 / 12) := by
  exact CorrelatedToB.bounded_gap a b q r ha₀ ha₁ hb₀ hb₁

/-- Theorem 5(1). -/
theorem finite_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ₁ θ₂ : σ → ℝ) (a b q r δ : ℝ) (hδ : 0 < δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|)
    (h₁ : ∀ i, value θ₁ (P i) = cutMix a b q r (1 / 3) i)
    (h₂ : ∀ i, value θ₂ (P i) = cutMix a b q r (2 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  exact CorrelatedToB.finite_noncut_certificate P θ₁ θ₂ a b q r δ hδ ha hb h₁ h₂

/-- Theorem 5(2). -/
theorem uniform_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ : σ → ℝ) (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1)
    (h : ∀ i, value θ (P i) = cutMix a b q r (1 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  exact CorrelatedToB.uniform_noncut_certificate P θ a b q r ha₀ ha₁ hb₀ hb₁ h

end CorrelatedToBChallenge
