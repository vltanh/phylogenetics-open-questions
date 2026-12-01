import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace LilyLongBranch

noncomputable section

abbrev Letter := Fin 4
abbrev Word := Fin 4 → Letter
abbrev FourierIndex := Letter × Letter × Letter

def xor4 (a b : Letter) : Letter := ⟨Nat.xor a.val b.val % 4, Nat.mod_lt _ (by decide)⟩

def fourth (g : FourierIndex) : Letter := xor4 (xor4 g.1 g.2.1) g.2.2

def zeroIndex : FourierIndex := (0, 0, 0)

def firstCherry (g : FourierIndex) : Prop :=
  g.1 = 0 ∧ g.2.1 = 0 ∧ g.2.2 ≠ 0

instance (g : FourierIndex) : Decidable (firstCherry g) := by
  unfold firstCherry
  infer_instance

def walshInt (g x : Letter) : ℤ :=
  if ((g.val / 2) * (x.val / 2) + (g.val % 2) * (x.val % 2)) % 2 = 0 then 1 else -1

def signInt (g : FourierIndex) (x : Word) : ℤ :=
  walshInt g.1 (x 0) * walshInt g.2.1 (x 1) *
    walshInt g.2.2 (x 2) * walshInt (fourth g) (x 3)

def sign (g : FourierIndex) (x : Word) : ℝ := signInt g x

def pairStatistic (x y : Letter) : ℝ := if x = y then 3 else -1

def jc (r : ℝ) (x y : Letter) : ℝ :=
  if x = y then (1 + 3 * r) / 4 else (1 - r) / 4

def density (c : FourierIndex → ℝ) (x : Word) : ℝ :=
  ∑ g, sign g x * c g

def firstOrder (a β : ℝ) (g : FourierIndex) : ℝ :=
  if g = zeroIndex then 1 else if firstCherry g then a * β else 0

def retention (rate ν : ℝ) : ℝ := rate / (rate + 2 * ν)

def coefficientScale (rate ν : ℝ) : ℝ := 2 * retention rate ν / ν

def cherryCoefficient (rate ν β : ℝ) : ℝ :=
  retention rate ν * (4 * β / (4 * β + 2 * ν))

def laplaceFactor (r s : ℝ) : ℝ := r / (r + s)

/-- Continuation through one population containing the first cherry. The only
possible coalescent merger has rate rate; r is the next speciation rate. -/
def raceValue (r rate ν w₄ w₃ u v : ℝ) : ℝ :=
  (r * u + rate * (r * v / (r + ν * w₃))) / (r + rate + ν * w₄)

def twoPhaseCoefficient (β rate ν w₄ w₃ u v : ℝ) : ℝ :=
  (4 * β / (4 * β + ν * w₄)) * raceValue (3 * β) rate ν w₄ w₃ u v

def chargedFour (g : FourierIndex) : ℕ :=
  (if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
    (if g.2.2 = 0 then 0 else 1) + (if fourth g = 0 then 0 else 1)

def chargedThree (g : FourierIndex) : ℕ :=
  (if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
    (if xor4 g.2.2 (fourth g) = 0 then 0 else 1)

/-- Discounted future-character expectations after the second speciation,
according to whether the first cherry has merged. Actual MSC interpretation
of these expectations is the explicitly documented stochastic boundary. -/
structure ContinuationData where
  unmerged : FourierIndex → ℝ
  merged : FourierIndex → ℝ
  unmerged_nonneg : ∀ g, 0 ≤ unmerged g
  unmerged_le_one : ∀ g, unmerged g ≤ 1
  merged_nonneg : ∀ g, 0 ≤ merged g
  merged_le_one : ∀ g, merged g ≤ 1

/-- Literal first-two-phase constructor. Later genealogy details enter only
through bounded continuations; the early competing-clock calculation is
performed here, rather than supplied as an already finished Fourier bound. -/
def continuationTable (rate ν β : ℝ) (c : ContinuationData) (g : FourierIndex) : ℝ :=
  if g = zeroIndex then 1 else if firstCherry g then cherryCoefficient rate ν β
  else twoPhaseCoefficient β rate ν (chargedFour g) (chargedThree g)
    (c.unmerged g) (c.merged g)

def finiteMean (p : Word → ℝ) (f : Word → ℝ) : ℝ := ∑ x, p x * f x

/-- Centered per-site score; subtracting log 256 from every score does not
affect any ranking. -/
def score (p q : Word → ℝ) : ℝ := finiteMean p (fun x => Real.log (256 * q x))

def symDenominator (d : Fin 6 → ℝ) : ℝ :=
  d 0 + d 1 + (d 2 + d 3 + d 4 + d 5) / 2

def asymDenominator (d : Fin 6 → ℝ) : ℝ :=
  d 0 + (d 1 + d 2) / 2 + 2 * (d 3 + d 4 + d 5) / 3

/-- The displayed source formula repeats the third ordered distance in its
last sum. Both conventions are covered, rather than silently correcting it. -/
def printedAsymDenominator (d : Fin 6 → ℝ) : ℝ :=
  d 0 + (d 1 + d 2) / 2 + 2 * (d 2 + d 3 + d 4 + d 5) / 3

def betaSym (d : Fin 6 → ℝ) : ℝ := 3 / symDenominator d
def betaAsym (d : Fin 6 → ℝ) : ℝ := 3 / asymDenominator d
def betaAsymPrinted (d : Fin 6 → ℝ) : ℝ := 3 / printedAsymDenominator d

def rootWeight {ι : Type*} (prior : ι → ℝ) (s : ι → ℝ) (n : ℝ) (i : ι) : ℝ :=
  prior i * Real.exp (n * s i)

def posteriorMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (s : ι → ℝ) (n : ℝ) (A : Finset ι) : ℝ :=
  (∑ i ∈ A, rootWeight prior s n i) / ∑ i, rootWeight prior s n i

end
end LilyLongBranch
-- END SHARED DEFINITIONS

open scoped Topology

open LilyLongBranch Filter

namespace LilyLongBranchChallenge

theorem sign_abs (g : FourierIndex) (x : Word) : |sign g x| = 1 := by
  sorry

theorem zero_sign (x : Word) : sign zeroIndex x = 1 := by
  sorry

theorem fourier_counts : Fintype.card FourierIndex = 64 ∧
    (Finset.univ.filter firstCherry).card = 3 ∧
    (Finset.univ.filter (fun g : FourierIndex => g ≠ zeroIndex ∧ ¬firstCherry g)).card = 60 := by
  sorry

theorem cherry_character_sum (x : Word) :
    (∑ g : FourierIndex, if firstCherry g then sign g x else 0) =
      pairStatistic (x 2) (x 3) := by
  sorry

theorem first_order_density (a β : ℝ) (x : Word) :
    density (firstOrder a β) x = 1 + a * β * pairStatistic (x 2) (x 3) := by
  sorry

theorem noncherry_has_two_charges : ∀ g : FourierIndex,
    g ≠ zeroIndex → ¬firstCherry g →
      2 ≤ ((if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
        (if g.2.2 = 0 then 0 else 1) + (if fourth g = 0 then 0 else 1) : ℕ) ∧
      2 ≤ ((if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
        (if xor4 g.2.2 (fourth g) = 0 then 0 else 1) : ℕ) := by
  sorry

theorem pair_statistic_bound (a b : Letter) : |pairStatistic a b| ≤ 3 := by
  sorry

theorem density_remainder {c : FourierIndex → ℝ} {a β b : ℝ}
    (hb : 0 ≤ b) (hz : c zeroIndex = 1)
    (hc : ∀ g, firstCherry g → |c g - a * β| ≤ 4 * b ^ 2)
    (ho : ∀ g, g ≠ zeroIndex → ¬firstCherry g → |c g| ≤ 3 * b ^ 2)
    (x : Word) :
    |density c x - (1 + a * β * pairStatistic (x 2) (x 3))| ≤ 192 * b ^ 2 := by
  sorry

theorem retention_bounds {rate ν : ℝ} (hrate : 0 < rate) (hν : 0 < ν) :
    0 < retention rate ν ∧ retention rate ν ≤ 1 := by
  sorry

theorem coefficient_scale_bounds {rate ν : ℝ} (hrate : 0 < rate) (hν : 0 < ν) :
    0 < coefficientScale rate ν ∧ coefficientScale rate ν ≤ 2 / ν := by
  sorry

theorem cherry_error_identity {rate ν β : ℝ} (hrate : 0 < rate)
    (hν : 0 < ν) (hβ : 0 ≤ β) :
    coefficientScale rate ν * β - cherryCoefficient rate ν β =
      4 * retention rate ν * β ^ 2 / (ν * (2 * β + ν)) := by
  sorry

theorem cherry_coefficient_error {rate ν β : ℝ} (hrate : 0 < rate)
    (hν : 0 < ν) (hβ : 0 ≤ β) :
    |cherryCoefficient rate ν β - coefficientScale rate ν * β| ≤
      4 * (β / ν) ^ 2 := by
  sorry

theorem race_value_bound {r rate ν w₄ w₃ u v : ℝ}
    (hr : 0 < r) (hrate : 0 ≤ rate) (hν : 0 < ν)
    (hw₄ : 2 ≤ w₄) (hw₃ : 2 ≤ w₃)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ raceValue r rate ν w₄ w₃ u v ∧
      raceValue r rate ν w₄ w₃ u v ≤ r / (r + 2 * ν) := by
  sorry

theorem two_phase_bound {β rate ν w₄ w₃ u v : ℝ}
    (hβ : 0 < β) (hrate : 0 ≤ rate) (hν : 0 < ν)
    (hw₄ : 2 ≤ w₄) (hw₃ : 2 ≤ w₃)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ twoPhaseCoefficient β rate ν w₄ w₃ u v ∧
      twoPhaseCoefficient β rate ν w₄ w₃ u v ≤ 3 * (β / ν) ^ 2 := by
  sorry

theorem prior_density_certificate {c : FourierIndex → ℝ} {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β)
    (hz : c zeroIndex = 1)
    (hc : ∀ g, firstCherry g → c g = cherryCoefficient rate ν β)
    (ho : ∀ g, g ≠ zeroIndex → ¬firstCherry g →
      ∃ w₄ w₃ u v : ℝ, 2 ≤ w₄ ∧ 2 ≤ w₃ ∧ 0 ≤ u ∧ u ≤ 1 ∧
        0 ≤ v ∧ v ≤ 1 ∧ c g = twoPhaseCoefficient β rate ν w₄ w₃ u v)
    (x : Word) :
    |density c x - (1 + coefficientScale rate ν * β * pairStatistic (x 2) (x 3))| ≤
      192 * (β / ν) ^ 2 := by
  sorry

theorem continuation_density_certificate {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β)
    (c : ContinuationData) (x : Word) :
    |density (continuationTable rate ν β c) x -
      (1 + coefficientScale rate ν * β * pairStatistic (x 2) (x 3))| ≤
        192 * (β / ν) ^ 2 := by
  sorry

theorem pair_attenuation (r s : ℝ) (x y : Letter) :
    (∑ u : Letter, ∑ v : Letter, jc r x u * jc s y v * pairStatistic u v) =
      r * s * pairStatistic x y := by
  sorry

theorem pair_mean_identity {p : Word → ℝ} (hp : ∑ x, p x = 1) (i j : Fin 4) :
    finiteMean p (fun x => pairStatistic (x i) (x j)) =
      4 * (∑ x : Word, if x i = x j then p x else 0) - 1 := by
  sorry

theorem log_density_remainder {D t s b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 32)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * b) (hs : |s| ≤ 3)
    (hD : |D - (1 + t * s)| ≤ 192 * b ^ 2) :
    0 < D ∧ |Real.log D - t * s| ≤ 512 * b ^ 2 := by
  sorry

theorem balanced_density_remainder {D₁ D₂ t s₁ s₂ B : ℝ}
    (h₁ : |D₁ - (1 + t * s₁)| ≤ B)
    (h₂ : |D₂ - (1 + t * s₂)| ≤ B) :
    |(D₁ + D₂) / 2 - (1 + t * ((s₁ + s₂) / 2))| ≤ B := by
  sorry

theorem balanced_statistic_bound {s₁ s₂ : ℝ}
    (h₁ : |s₁| ≤ 3) (h₂ : |s₂| ≤ 3) : |(s₁ + s₂) / 2| ≤ 3 := by
  sorry

theorem finite_mean_error {p f g : Word → ℝ} {B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (h : ∀ x, |f x - g x| ≤ B) :
    |finiteMean p f - finiteMean p g| ≤ B := by
  sorry

theorem score_error {p q S : Word → ℝ} {t B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (h : ∀ x, |Real.log (256 * q x) - t * S x| ≤ B) :
    |score p q - t * finiteMean p S| ≤ B := by
  sorry

theorem long_branch_score_gap {a κ b βA e C good bad : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hb : 0 < b)
    (hA0 : 0 ≤ βA) (hA : b / 2 ≤ βA) (hAb : βA ≤ b)
    (hC : 0 ≤ C) (he : 0 ≤ e) (heκ : e ≤ κ / 8)
    (hsmall : C * b ≤ 3 * a * κ / 16)
    (hgood : 3 * a * κ * βA - C * βA ^ 2 ≤ good)
    (hbad : bad ≤ 3 * a * e * b + C * b ^ 2) :
    3 * a * κ * b / 4 ≤ good - bad ∧ bad < good := by
  sorry

theorem empirical_denominators {d : Fin 6 → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hord : Monotone d) :
    asymDenominator d ≤ 2 * symDenominator d ∧
      printedAsymDenominator d ≤ 2 * symDenominator d ∧
      asymDenominator d ≤ printedAsymDenominator d := by
  sorry

theorem empirical_beta_comparison {d : Fin 6 → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hord : Monotone d)
    (hDs : 0 < symDenominator d) (hDa : 0 < asymDenominator d) :
    (0 < betaAsym d ∧ max (betaSym d) (betaAsym d) / 2 ≤ betaAsym d) ∧
    (0 < betaAsymPrinted d ∧ max (betaSym d) (betaAsymPrinted d) / 2 ≤ betaAsymPrinted d) := by
  sorry

theorem empirical_denominator_lower {d : Fin 6 → ℝ} {v : ℝ}
    (hd : ∀ i, 0 ≤ d i)
    (hv : ∀ i : Fin 6, 1 ≤ i → v ≤ d i) :
    3 * v ≤ symDenominator d ∧ 3 * v ≤ asymDenominator d ∧
      3 * v ≤ printedAsymDenominator d := by
  sorry

theorem empirical_beta_upper {d : Fin 6 → ℝ} {ν R : ℝ}
    (hν : 0 < ν) (hR : 0 < R) (hd : ∀ i, 0 ≤ d i)
    (hfast : ∀ i : Fin 6, 1 ≤ i → R / (2 * ν) ≤ d i) :
    max (betaSym d) (betaAsym d) ≤ 2 * ν / R ∧
      max (betaSym d) (betaAsymPrinted d) ≤ 2 * ν / R := by
  sorry

theorem exp_negative_threshold {R κ : ℝ} (hκ : 0 < κ)
    (hR : Real.log (8 / κ) ≤ R) : Real.exp (-R) ≤ κ / 8 := by
  sorry

theorem terminal_threshold {rate ν κ R b : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hκ : 0 < κ)
    (hR64 : 64 ≤ R)
    (hRlarge : 8192 ≤ 3 * retention rate ν * κ * R)
    (hb0 : 0 ≤ b) (hb : b ≤ 2 * ν / R) :
    b / ν ≤ 1 / 32 ∧ (512 / ν ^ 2) * b ≤ 3 * coefficientScale rate ν * κ / 16 := by
  sorry

theorem estimated_score_tendsto {Θ : Type*} [TopologicalSpace Θ]
    {p : Word → ℝ} {pN : ℕ → Word → ℝ} {θ : Θ} {θN : ℕ → Θ}
    {q : Θ → Word → ℝ}
    (hp : ∀ x, Tendsto (fun n => pN n x) atTop (𝓝 (p x)))
    (hθ : Tendsto θN atTop (𝓝 θ))
    (hq : ∀ x, ContinuousAt (fun t => q t x) θ)
    (hpos : ∀ x, 0 < q θ x) :
    Tendsto (fun n => score (pN n) (q (θN n))) atTop (𝓝 (score p (q θ))) := by
  sorry

theorem posterior_mass_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 ≤ prior i) (s : ι → ℝ) (n : ℝ) (A : Finset ι) :
    0 ≤ posteriorMass prior s n A := by
  sorry

theorem posterior_gap_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 < prior i) (s : ι → ℝ)
    (n δ : ℝ) (hn : 0 ≤ n) (A : Finset ι) (j : ι)
    (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    posteriorMass prior s n A ≤
      ((∑ i ∈ A, prior i) / prior j) * Real.exp (-n * δ) := by
  sorry

theorem eventual_score_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} {sN : ℕ → ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (A : Finset ι) (j : ι) (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    ∀ᶠ n in atTop, ∀ i ∈ A, sN n i + δ / 2 ≤ sN n j := by
  sorry

theorem grouped_posterior_vanishes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 < prior i)
    {s : ι → ℝ} {sN : ℕ → ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (A : Finset ι) (j : ι) (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    Tendsto (fun n => posteriorMass prior (sN n) n A) atTop (𝓝 0) := by
  sorry

theorem prior_log_certificate {c : FourierIndex → ℝ} {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β) (hsmall : β / ν ≤ 1 / 32)
    (hz : c zeroIndex = 1)
    (hc : ∀ g, firstCherry g → c g = cherryCoefficient rate ν β)
    (ho : ∀ g, g ≠ zeroIndex → ¬firstCherry g →
      ∃ w₄ w₃ u v : ℝ, 2 ≤ w₄ ∧ 2 ≤ w₃ ∧ 0 ≤ u ∧ u ≤ 1 ∧
        0 ≤ v ∧ v ≤ 1 ∧ c g = twoPhaseCoefficient β rate ν w₄ w₃ u v)
    (x : Word) :
    0 < density c x ∧
      |Real.log (density c x) - coefficientScale rate ν * β * pairStatistic (x 2) (x 3)| ≤
        512 * (β / ν) ^ 2 := by
  sorry

theorem continuation_log_certificate {rate ν β : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hβ : 0 < β) (hsmall : β / ν ≤ 1 / 32)
    (c : ContinuationData) (x : Word) :
    0 < density (continuationTable rate ν β c) x ∧
      |Real.log (density (continuationTable rate ν β c) x) -
        coefficientScale rate ν * β * pairStatistic (x 2) (x 3)| ≤
        512 * (β / ν) ^ 2 := by
  sorry

theorem candidate_score_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Word → ℝ} {q S : ι → Word → ℝ} {β : ι → ℝ}
    {a κ b e C : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hb : 0 < b)
    (hC : 0 ≤ C) (he0 : 0 ≤ e) (he : e ≤ κ / 8)
    (hsmall : C * b ≤ 3 * a * κ / 16)
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (hβ0 : ∀ i, 0 ≤ β i) (hβb : ∀ i, β i ≤ b)
    (herr : ∀ i x, |Real.log (256 * q i x) - a * β i * S i x| ≤ C * (β i) ^ 2)
    (A : Finset ι) (j : ι) (hβj : b / 2 ≤ β j)
    (hgood : 3 * κ ≤ finiteMean p (S j))
    (hbad : ∀ i ∈ A, finiteMean p (S i) ≤ 3 * e) :
    ∀ i ∈ A, 3 * a * κ * b / 4 ≤ score p (q j) - score p (q i) := by
  sorry

theorem lily_long_branch_inconsistency {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Word → ℝ} {q S : ι → Word → ℝ} {β : ι → ℝ}
    {a κ b e C : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hb : 0 < b)
    (hC : 0 ≤ C) (he0 : 0 ≤ e) (he : e ≤ κ / 8)
    (hsmall : C * b ≤ 3 * a * κ / 16)
    (hp : ∀ x, 0 ≤ p x) (hnorm : ∑ x, p x = 1)
    (hβ0 : ∀ i, 0 ≤ β i) (hβb : ∀ i, β i ≤ b)
    (herr : ∀ i x, |Real.log (256 * q i x) - a * β i * S i x| ≤ C * (β i) ^ 2)
    (A : Finset ι) (j : ι) (hβj : b / 2 ≤ β j)
    (hgood : 3 * κ ≤ finiteMean p (S j))
    (hbad : ∀ i ∈ A, finiteMean p (S i) ≤ 3 * e)
    (prior : ι → ℝ) (hprior : ∀ i, 0 < prior i)
    {sN : ℕ → ι → ℝ}
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (score p (q i)))) :
    Tendsto (fun n => posteriorMass prior (sN n) n A) atTop (𝓝 0) := by
  sorry

end LilyLongBranchChallenge
