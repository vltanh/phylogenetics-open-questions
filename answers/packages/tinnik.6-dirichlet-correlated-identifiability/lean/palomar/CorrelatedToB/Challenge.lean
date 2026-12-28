import Mathlib

/-! Challenge-only holes. The Solution imports the proof modules. This draft has not been compiled. -/

-- BEGIN SHARED DEFINITIONS
namespace CorrelatedToB

def base (γ : ℝ) (b : Bool) : ℝ := if b then γ else 1 - γ

/-- Pólya predictive probability after `c₀` false and `c₁` true draws. -/
noncomputable def draw (γ ρ : ℝ) (c₀ c₁ : ℕ) (b : Bool) : ℝ :=
  if c₀ + c₁ = 0 then base γ b else
    ((1 - ρ) * base γ b + ρ * (if b then (c₁ : ℝ) else c₀)) /
      (1 + ((c₀ : ℝ) + (c₁ : ℝ) - 1) * ρ)

noncomputable def routeWeight (γ ρ : ℝ) (c₀ c₁ : ℕ) : List Bool → ℝ
  | [] => 1
  | false :: w => draw γ ρ c₀ c₁ false * routeWeight γ ρ (c₀ + 1) c₁ w
  | true :: w => draw γ ρ c₀ c₁ true * routeWeight γ ρ c₀ (c₁ + 1) w

noncomputable def completionMass (γ ρ : ℝ) (c₀ c₁ : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => draw γ ρ c₀ c₁ false * completionMass γ ρ (c₀ + 1) c₁ n +
      draw γ ρ c₀ c₁ true * completionMass γ ρ c₀ (c₁ + 1) n

def pairTopology (i j : Fin 4) : Fin 3 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0 else
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 2

def Distinct4 (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- An unrolled quartet computation. A `coal` node has one continuation for
survival and one for each of the unordered pairs of its `k` lineages. A `route`
node is one explicit Pólya draw. Leaf values are event indicators or root
completion probabilities. -/
inductive Program (σ : Type*) where
  | leaf (r : ℝ)
  | route (parameter : σ) (ρ : ℝ) (c₀ c₁ : ℕ)
      (left right : Program σ)
  | coal (parameter : σ) (k : ℕ) (survive : Program σ)
      (merge : Fin (k.choose 2) → Program σ)
  | mixture (m : ℕ) (weight : Fin m → ℝ) (branch : Fin m → Program σ)

noncomputable def value {σ : Type*} (θ : σ → ℝ) : Program σ → ℝ
  | .leaf r => r
  | .route a ρ c₀ c₁ left right =>
      draw (θ a) ρ c₀ c₁ false * value θ left +
      draw (θ a) ρ c₀ c₁ true * value θ right
  | .coal a k survive merge =>
      if k.choose 2 = 0 then value θ survive else
        (θ a) ^ (k.choose 2) * value θ survive +
          (1 - (θ a) ^ (k.choose 2)) / (k.choose 2 : ℝ) *
            ∑ j, value θ (merge j)
  | .mixture _ weight branch => ∑ j, weight j * value θ (branch j)

noncomputable def drawPoly {σ : Type*} (a : σ) (ρ : ℝ) (c₀ c₁ : ℕ)
    (b : Bool) : MvPolynomial σ ℝ :=
  let g : MvPolynomial σ ℝ := if b then MvPolynomial.X a else 1 - MvPolynomial.X a
  if c₀ + c₁ = 0 then g else
    MvPolynomial.C (1 / (1 + ((c₀ : ℝ) + (c₁ : ℝ) - 1) * ρ)) *
      (MvPolynomial.C (1 - ρ) * g +
        MvPolynomial.C (ρ * (if b then (c₁ : ℝ) else c₀)))

noncomputable def polynomial {σ : Type*} : Program σ → MvPolynomial σ ℝ
  | .leaf r => MvPolynomial.C r
  | .route a ρ c₀ c₁ left right =>
      drawPoly a ρ c₀ c₁ false * polynomial left +
      drawPoly a ρ c₀ c₁ true * polynomial right
  | .coal a k survive merge =>
      if k.choose 2 = 0 then polynomial survive else
        MvPolynomial.X a ^ (k.choose 2) * polynomial survive +
          MvPolynomial.C (1 / (k.choose 2 : ℝ)) *
            (1 - MvPolynomial.X a ^ (k.choose 2)) *
              ∑ j, polynomial (merge j)
  | .mixture _ weight branch => ∑ j, MvPolynomial.C (weight j) * polynomial (branch j)

def UnitInterval (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def Valid {σ : Type*} : Program σ → Prop
  | .leaf r => UnitInterval r
  | .route _ ρ _ _ left right => UnitInterval ρ ∧ Valid left ∧ Valid right
  | .coal _ _ survive merge => Valid survive ∧ ∀ j, Valid (merge j)
  | .mixture _ weight branch =>
      (∀ j, 0 ≤ weight j) ∧ (∑ j, weight j) = 1 ∧ ∀ j, Valid (branch j)

def cutMix (a b q r t : ℝ) : Fin 3 → ℝ := ![
  t * (q + a) + (1 - t) * r,
  t * q + (1 - t) * (r + b),
  t * q + (1 - t) * r]

def GapAtLeast (v : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  δ ≤ |v 0 - v 1| ∧ δ ≤ |v 0 - v 2| ∧ δ ≤ |v 1 - v 2|

def Noncut (v : Fin 3 → ℝ) : Prop :=
  v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2

noncomputable def separationPolynomial {σ : Type*} (P : Fin 3 → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ := (P 0 - P 1) * (P 0 - P 2) * (P 1 - P 2)

end CorrelatedToB
-- END SHARED DEFINITIONS

namespace CorrelatedToBChallenge
open CorrelatedToB
variable {σ : Type*}

/-- Lemma 1(1). -/
theorem draw_stochastic (γ ρ : ℝ) (hγ : UnitInterval γ) (hρ : UnitInterval ρ)
    (c₀ c₁ : ℕ) :
    0 ≤ draw γ ρ c₀ c₁ false ∧ 0 ≤ draw γ ρ c₀ c₁ true ∧
      draw γ ρ c₀ c₁ false + draw γ ρ c₀ c₁ true = 1 := by
  sorry

/-- Lemma 1(2), exchangeability. -/
theorem route_permutation (γ ρ : ℝ) (hρ : UnitInterval ρ)
    {u v : List Bool} (h : u.Perm v) (c₀ c₁ : ℕ) :
    routeWeight γ ρ c₀ c₁ u = routeWeight γ ρ c₀ c₁ v := by
  sorry

/-- Lemma 1(2), normalization. -/
theorem routing_completion_mass (γ ρ : ℝ) (hρ : UnitInterval ρ)
    (n c₀ c₁ : ℕ) : completionMass γ ρ c₀ c₁ n = 1 := by
  sorry

/-- Lemma 1(3), deterministic inheritance. -/
theorem routing_vertices (ρ : ℝ) (hρ : UnitInterval ρ) (w : List Bool) :
    (routeWeight 0 ρ 0 0 w = if w.all (fun b => !b) then 1 else 0) ∧
    (routeWeight 1 ρ 0 0 w = if w.all id then 1 else 0) := by
  sorry

/-- Lemma 1(3), one lineage. -/
theorem single_lineage (γ ρ : ℝ) (b : Bool) :
    routeWeight γ ρ 0 0 [b] = base γ b := by
  sorry

/-- Lemma 1(4), independent endpoint. -/
theorem independent_draw (γ : ℝ) (c₀ c₁ : ℕ) (b : Bool) :
    draw γ 0 c₀ c₁ b = base γ b := by
  sorry

/-- Lemma 1(4), common endpoint. -/
theorem common_pure_draw (γ : ℝ) (c : ℕ) (hc : 0 < c) :
    draw γ 1 c 0 false = 1 ∧ draw γ 1 c 0 true = 0 ∧
    draw γ 1 0 c false = 0 ∧ draw γ 1 0 c true = 1 := by
  sorry

/-- Proposition 2(1). -/
theorem program_polynomial (P : Program σ) (θ : σ → ℝ) :
    MvPolynomial.eval θ (polynomial P) = value θ P := by
  sorry

/-- Proposition 2(2), probability bounds. -/
theorem program_unitInterval (P : Program σ) (hP : Valid P)
    (θ : σ → ℝ) (hθ : ∀ a, UnitInterval (θ a)) : UnitInterval (value θ P) := by
  sorry

/-- Proposition 2(2), total mass. -/
theorem first_merger_mass (x : ℝ) (k : ℕ) :
    (if k.choose 2 = 0 then 1 else
      x ^ (k.choose 2) + (1 - x ^ (k.choose 2)) / (k.choose 2 : ℝ) *
        ∑ _j : Fin (k.choose 2), (1 : ℝ)) = 1 := by
  sorry

/-- Proposition 2(3). -/
theorem one_lineage_program (a : σ) (ρ : ℝ) (L R : Program σ) (θ : σ → ℝ) :
    value θ (.route a ρ 0 0 L R) =
      (1 - θ a) * value θ L + θ a * value θ R := by
  sorry

/-- Proposition 2(4). -/
theorem complementary_mergers (a b c d : Fin 4) (h : Distinct4 a b c d) :
    pairTopology a b = pairTopology c d := by
  sorry

/-- Lemma 3, unique bad mixture. -/
theorem unique_bad_mixing (a b q r s t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs₀ : 0 < s) (hs₁ : s < 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs : ¬ Noncut (cutMix a b q r s))
    (ht : ¬ Noncut (cutMix a b q r t)) : s = t := by
  sorry

/-- Lemma 3, constructive gap. -/
theorem two_choice_gap (a b q r δ : ℝ) (hδ : 0 ≤ δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) :
    GapAtLeast (cutMix a b q r (1 / 3)) (δ / 3) ∨
      GapAtLeast (cutMix a b q r (2 / 3)) (δ / 3) := by
  sorry

/-- Lemma 4, cut excess. -/
theorem long_cut_excess (p q : ℝ) (hp : (3 / 4 : ℝ) ≤ p) (hp₁ : p ≤ 1)
    (hs : p + 2 * q = 1) : (5 / 8 : ℝ) ≤ p - q ∧ p - q ≤ 1 := by
  sorry

/-- Lemma 4, uniform gap. -/
theorem bounded_gap (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1) :
    GapAtLeast (cutMix a b q r (1 / 3)) (1 / 12) := by
  sorry

/-- Theorem 5(1). -/
theorem finite_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ₁ θ₂ : σ → ℝ) (a b q r δ : ℝ) (hδ : 0 < δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|)
    (h₁ : ∀ i, value θ₁ (P i) = cutMix a b q r (1 / 3) i)
    (h₂ : ∀ i, value θ₂ (P i) = cutMix a b q r (2 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  sorry

/-- Theorem 5(2). -/
theorem uniform_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ : σ → ℝ) (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1)
    (h : ∀ i, value θ (P i) = cutMix a b q r (1 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  sorry

end CorrelatedToBChallenge
