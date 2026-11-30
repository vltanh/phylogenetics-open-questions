module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace BipartitionCover
open scoped BigOperators

/-- The established Kingman monophyly formula. `1 ≤ a < n` is required in applications. -/
def cladeFloor (n a : ℕ) : ℝ :=
  2 * (n : ℝ) / ((a : ℝ) * (a + 1) * (n.choose a : ℝ))

/-- The established star split formula, including reciprocal-monophyly subtraction. -/
def starSplit (n a : ℕ) : ℝ :=
  cladeFloor n a + cladeFloor n (n-a) - 2 / (((n:ℝ)-1) * (n.choose a:ℝ))

def denominator (n a : ℕ) : ℝ := (a:ℝ) * (a+1) * (n.choose a:ℝ)
def centralScale (m : ℕ) : ℝ := (m:ℝ) * ((2*m).choose m:ℝ)
def universalFloor (n : ℕ) : ℝ := cladeFloor n (n/2+1)

def windowUpper (m : ℕ) : ℝ := 16 / centralScale m

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- A target's presence in the current missing-target set. -/
def mark (i : I) (S : Finset I) : ℝ := if i ∈ S then 1 else 0

def missingMass (μ : FiniteLaw Ω) (hits : Ω → Finset I) (i : I) : ℝ :=
  ∑ x, μ.weight x * (if i ∉ hits x then 1 else 0)

def jointMissingMass (μ : FiniteLaw Ω) (hits : Ω → Finset I) (i j : I) : ℝ :=
  ∑ x, μ.weight x * (if i ∉ hits x ∧ j ∉ hits x then 1 else 0)

/-- Exact iid experiment: each locus deletes its reported targets from those still missing. -/
def run (μ : FiniteLaw Ω) (hits : Ω → Finset I) :
    ℕ → (Finset I → ℝ) → Finset I → ℝ
  | 0, payoff, S => payoff S
  | k+1, payoff, S => ∑ x, μ.weight x * run μ hits k payoff (S \ hits x)

def failurePayoff (S : Finset I) : ℝ := if S = ∅ then 0 else 1

def failure (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) : ℝ :=
  run μ hits k failurePayoff Finset.univ

def firstMoment (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) : ℝ :=
  run μ hits k (fun S => (S.card:ℝ)) Finset.univ

def secondMoment (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) : ℝ :=
  run μ hits k (fun S => (S.card:ℝ)^2) Finset.univ

/-- The form of compatibility relevant to two clusters on the same side of a split. -/
def NestedOrDisjoint {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A finite positive linear functional: used only to expose a general second-moment lemma. -/
structure PositiveFunctional (X : Type*) where
  apply : (X → ℝ) → ℝ
  add : ∀ f g, apply (fun x => f x + g x) = apply f + apply g
  smul : ∀ c f, apply (fun x => c * f x) = c * apply f
  nonneg : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ apply f

noncomputable def eventMass (μ : FiniteLaw Ω) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, μ.weight x * (if E x then 1 else 0)

noncomputable def collisionMass {α : Type*} [DecidableEq α]
    (μ : FiniteLaw Ω) (E : Ω → Prop) (F : Ω → Finset (Finset α)) (A : Finset α) : ℝ :=
  eventMass μ (fun x => E x ∧ A ∈ F x)

/-- Exact expectation of a payoff on `k` independent Bernoulli(`q`) bits.
`true` records a local event that excludes a particular species split. -/
def coinRun (q : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, payoff => payoff []
  | k+1, payoff =>
      q * coinRun q k (fun xs => payoff (true :: xs)) +
      (1-q) * coinRun q k (fun xs => payoff (false :: xs))

/-- Probability that none of `M` independent rows consists entirely of bad bits.
Each row is sampled by the explicit `coinRun` experiment, with `k` loci per row. -/
def blockerSurvival (q : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | M+1 => coinRun q k (fun xs => if false ∈ xs then blockerSurvival q k M else 0)

/-- The disjoint-three-taxon MSC obstruction: no cherry merger on `f`, then
an incompatible first merger on a protected population segment of length `h`. -/
def tripleBlocker (f h : ℝ) : ℝ :=
  (2/3) * Real.exp (-f) * (1-Real.exp (-3*h))

/-- Sum of the maximal pair rates in a balanced `2^r`-taxon subtree,
including its stem population. -/
def balancedBudget : ℕ → ℝ
  | 0 => 0
  | r+1 => 2*balancedBudget r + (2:ℝ)^(r+1)*((2:ℝ)^(r+1)-1)/2

/-- Three escape events for one protected balanced block: excess early mergers,
monophyly of its designated half, or incomplete stem absorption. -/
def balancedEscape (m : ℝ) : ℝ :=
  Real.exp (-m/4) + 32*Real.exp (-m*Real.log 2) + (2*m-1)*Real.exp (-m)

/-- Compatibility of unoriented splits, represented by one side inside `U`. -/
def CompatibleSplitSides {α : Type*} [DecidableEq α]
    (U A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = U

end BipartitionCover
-- END SHARED DEFINITIONS

namespace BipartitionCoverChallenge
open BipartitionCover
open scoped BigOperators

/-- Lemma 1. Intentional challenge target. -/
theorem clade_floor_minimum {n a : ℕ} (hn : 4 ≤ n) (ha : 1 ≤ a) (han : a < n) :
    universalFloor n ≤ cladeFloor n a := by
  sorry

/-- Lemma 1 even formula. Intentional challenge target. -/
theorem universal_floor_even (m : ℕ) (hm : 2 ≤ m) :
    universalFloor (2*m) = 4 / (((m:ℝ)+2)*((2*m).choose m:ℝ)) := by
  sorry

/-- Lemma 1 odd formula. Intentional challenge target. -/
theorem universal_floor_odd (m : ℕ) (hm : 2 ≤ m) :
    universalFloor (2*m+1) = 2 / (((m:ℝ)+2)*((2*m).choose m:ℝ)) := by
  sorry

/-- Section 4 sharper central confidence bound. Intentional challenge target. -/
theorem central_split_upper (m : ℕ) (hm : 2 ≤ m) :
    2*starSplit (2*m) m ≤ windowUpper m := by
  sorry

/-- Lemma 4 binomial induction. Intentional challenge target. -/
theorem central_binomial_window (m s : ℕ) (hm : 0 < m) (hs : s ≤ m) :
    (1-2*(s:ℝ)^2/m)*((2*m).choose m:ℝ) ≤ ((2*m).choose (m+s):ℝ) := by
  sorry

/-- Lemma 4 binomial ratio. Intentional challenge target. -/
theorem central_seven_eighths (m s : ℕ) (hm : 0 < m) (hs : s ≤ m)
    (hsmall : 16*s*s ≤ m) :
    (7/8:ℝ)*((2*m).choose m:ℝ) ≤ ((2*m).choose (m+s):ℝ) := by
  sorry

/-- Lemma 4 star marginals. Intentional challenge target. -/
theorem star_split_window (m s : ℕ) (hm : 4096 ≤ m) (hsmall : 16*s*s ≤ m) :
    starSplit (2*m) (m+s) ≤ windowUpper m := by
  sorry

/-- Lemma 3 compatible-set uniqueness. Intentional challenge target. -/
theorem large_compatible_unique {α : Type*} [DecidableEq α]
    {U A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ U)
    (heq : A.card = B.card) (hlarge : U.card < 2*A.card)
    (hcomp : NestedOrDisjoint A B) : A = B := by
  sorry

/-- Lemma 3 tree-side compatibility. Intentional challenge target. -/
theorem same_side_laminar {α : Type*} [DecidableEq α]
    {U V A B : Finset α} (hA : A ⊆ V) (hB : B ⊆ V) (hV : V ⊂ U)
    (hcomp : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = U) :
    NestedOrDisjoint A B := by
  sorry

/-- Lemma 3 collision mass. Intentional challenge target. -/
theorem exchangeable_collision_bound {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (μ : FiniteLaw Ω) (E : Ω → Prop) (F : Ω → Finset (Finset α))
    (B A₀ : Finset α) (k : ℕ)
    (hA₀ : A₀ ∈ B.powersetCard k) (hlarge : B.card < 2*k)
    (hcomp : ∀ x, E x → ∀ A ∈ F x, ∀ C ∈ F x,
      A ⊆ B → C ⊆ B → NestedOrDisjoint A C)
    (hequal : ∀ A ∈ B.powersetCard k,
      collisionMass μ E F A = collisionMass μ E F A₀) :
    (B.card.choose k:ℝ) * collisionMass μ E F A₀ ≤ eventMass μ E := by
  sorry

/-- Theorem 5 first moment. Intentional challenge target. -/
theorem first_moment_formula {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    firstMoment μ hits k = ∑ i, (missingMass μ hits i)^k := by
  sorry

/-- Theorem 5 second moment. Intentional challenge target. -/
theorem second_moment_formula {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    secondMoment μ hits k = ∑ i, ∑ j, (jointMissingMass μ hits i j)^k := by
  sorry

/-- Theorem 2 union bound. Intentional challenge target. -/
theorem cover_union_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    failure μ hits k ≤ ∑ i, (missingMass μ hits i)^k := by
  sorry

/-- Theorem 2 uniform bound. Intentional challenge target. -/
theorem cover_uniform_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (ρ : ℝ) (hρ : 0 ≤ 1-ρ)
    (hfloor : ∀ i, missingMass μ hits i ≤ 1-ρ) :
    failure μ hits k ≤ (Fintype.card I:ℝ) * (1-ρ)^k := by
  sorry

/-- Theorem 5 Cauchy--Schwarz. Intentional challenge target. -/
theorem positive_functional_second_moment {X : Type*} (F : PositiveFunctional X)
    (Y : X → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (hsecond : 0 < F.apply (fun x => Y x ^ 2)) :
    (F.apply Y)^2 ≤
      F.apply (fun x => if Y x = 0 then 0 else 1) * F.apply (fun x => Y x ^ 2) := by
  sorry

/-- Theorem 5 exact iid Cauchy--Schwarz. Intentional challenge target. -/
theorem iid_second_moment_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (hsecond : 0 < secondMoment μ hits k) :
    (firstMoment μ hits k)^2 ≤ failure μ hits k * secondMoment μ hits k := by
  sorry

/-- Theorem 5 finite obstruction. Intentional challenge target. -/
theorem finite_cover_obstruction {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (u m : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hm : 0 < m)
    (hmarg : ∀ i, 1-u ≤ missingMass μ hits i ∧ missingMass μ hits i ≤ 1)
    (hjoint : ∀ i j, i ≠ j →
      1-missingMass μ hits i-missingMass μ hits j+jointMissingMass μ hits i j ≤ 2*u/m)
    (hfirst : 4 ≤ (Fintype.card I:ℝ)*(1-u)^k)
    (hfactor : (1+8*u/m)^k ≤ 5/4) :
    2/3 ≤ failure μ hits k := by
  sorry

/-- Theorem 5 logarithmic regime. Intentional challenge target. -/
theorem logarithmic_obstruction_conditions (k : ℕ) {L u m : ℝ}
    (hL : 16 ≤ L) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hm : 0 < m)
    (hk : (k:ℝ)*u ≤ Real.log L/4) (hLm : Real.log L ≤ m/16) :
    4 ≤ L*(1-u)^k ∧ (1+8*u/m)^k ≤ 5/4 := by
  sorry

/-- Theorem 2 exponential bound. Intentional challenge target. -/
theorem cover_exponential_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ 1-ρ) (hfloor : ∀ i, missingMass μ hits i ≤ 1-ρ) :
    failure μ hits k ≤ (Fintype.card I:ℝ)*Real.exp (-(k:ℝ)*ρ) := by
  sorry

/-- Section 4 confidence obstruction. Intentional challenge target. -/
theorem confidence_obstruction (k : ℕ) {q u δ : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1/2) (hu : 2*q ≤ u)
    (hδ : 0 < δ) (hprob : (1-q)^k ≤ δ) :
    Real.log (1/δ) ≤ (k:ℝ)*u := by
  sorry

/-- Lemma 6 finite coupled-law event bound. Intentional challenge target. -/
theorem coupled_event_bound {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (E F D : Ω → Prop) (hagree : ∀ x, ¬D x → (E x ↔ F x)) :
    |eventMass μ E-eventMass μ F| ≤ eventMass μ D := by
  sorry

/-- Lemma 6 dependent edge/locus union. Intentional challenge target. -/
theorem finite_event_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FiniteLaw Ω) (bad : J → Ω → Prop) :
    eventMass μ (fun x => ∃ j, bad j x) ≤ ∑ j, eventMass μ (bad j) := by
  sorry

/-- Lemma 6 coupling-error bound. Intentional challenge target. -/
theorem coupled_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FiniteLaw Ω) (E F : Ω → Prop) (bad : J → Ω → Prop)
    (β : ℝ) (hbad : ∀ j, eventMass μ (bad j) ≤ β)
    (hagree : ∀ x, (∀ j, ¬bad j x) → (E x ↔ F x)) :
    |eventMass μ E-eventMass μ F| ≤ (Fintype.card J:ℝ)*β := by
  sorry

/-- Section 4 positive branch transfer. Intentional challenge target. -/
theorem positive_branch_transfer (k : ℕ) {H F₀ Fε : ℝ}
    (hH : 0 < H) (hstar : 2/3 ≤ F₀)
    (hgap : |Fε-F₀| ≤ (k:ℝ)*H*(1/(6*H*((k:ℝ)+1)))) :
    1/2 < Fε := by
  sorry

/-- Section 4 combined lower bound. Intentional challenge target. -/
theorem combine_obstructions {k scale a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ scale)
    (h₁ : scale*a/256 ≤ k) (h₂ : scale*b/16 ≤ k) :
    scale*(a+b)/512 ≤ k := by
  sorry

/-- Lemma 4 integer window. Intentional challenge target. -/
theorem integer_window_parameters (m : ℕ) (hm : 4096 ≤ m) :
    let r := Nat.sqrt m / 4
    16 ≤ r+1 ∧ 16*r*r ≤ m ∧ 16*r ≤ m ∧ m ≤ (r+1)^4 := by
  sorry

/-- Lemma 4 collision denominator. Intentional challenge target. -/
theorem interior_binomial_lower (n d : ℕ) (hd : 1 ≤ d) (hdn : d < n) :
    n ≤ n.choose d := by
  sorry

/-- Lemma 4 pair bound. Intentional challenge target. -/
theorem collision_to_window_bound {p r u m C : ℝ}
    (hm : 0 < m) (hr : 0 ≤ r) (hC : m/2 ≤ C) (hp : p ≤ u)
    (hcollision : C*r ≤ p) : r ≤ 2*u/m := by
  sorry

/-- Section 4 logarithmic window size. Intentional challenge target. -/
theorem logarithmic_window_size {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hpow : m ≤ L^4) :
    Real.log m/4 ≤ Real.log L := by
  sorry

/-- Theorem 5 applied to the star marginal/collision inputs. Intentional challenge target. -/
theorem central_window_obstruction {Ω : Type*} [Fintype Ω]
    (m : ℕ) (hm : 4096 ≤ m)
    (μ : FiniteLaw Ω) (hits : Ω → Finset (Fin (Nat.sqrt m/4+1)))
    (k : ℕ)
    (hmarg : ∀ i, missingMass μ hits i = 1-starSplit (2*m) (m+i.val))
    (hvalid : ∀ i, missingMass μ hits i ≤ 1)
    (hpair : ∀ i j, i ≠ j →
      1-missingMass μ hits i-missingMass μ hits j+jointMissingMass μ hits i j ≤
        2*windowUpper m/(m:ℝ))
    (hk : (k:ℝ)*windowUpper m ≤ Real.log (Nat.sqrt m/4+1:ℕ)/4) :
    2/3 ≤ failure μ hits k := by
  sorry

/-- Theorem 7 wrong-pair split incompatibility. Supplied proof-script target. -/
theorem crossing_cherry_pairs {α : Type*} [DecidableEq α]
    (U : Finset α) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) (hd : d ∈ U) :
    ¬CompatibleSplitSides U {a,b} {a,c} := by
  sorry

/-- Theorem 7 exact independent-locus row. Supplied proof-script target. -/
theorem coin_row_survival (q c : ℝ) (k : ℕ) :
    coinRun q k (fun xs => if false ∈ xs then c else 0) = (1-q^k)*c := by
  sorry

/-- Theorem 7 exact independent-block product. Supplied proof-script target. -/
theorem independent_blocker_failure (q : ℝ) (k M : ℕ) :
    1-blockerSurvival q k M = 1-(1-q^k)^M := by
  sorry

/-- Theorem 7 exact logarithmic inversion. Supplied proof-script target. -/
theorem blocker_logarithmic_obstruction (k M : ℕ) {q δ : ℝ}
    (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-q^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(-Real.log q) := by
  sorry

/-- Theorem 7 lower probability floor. Supplied proof-script target. -/
theorem blocker_exponential_scale (k M : ℕ) {q δ d : ℝ}
    (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hfloor : Real.exp (-d) ≤ q)
    (hfailure : 1-(1-q^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*d := by
  sorry

/-- Theorem 7 finite protected-stem probability. Supplied proof-script target. -/
theorem triple_blocker_bounds {f h : ℝ} (hf : 0 < f)
    (hh : Real.log 2 ≤ 3*h) :
    Real.exp (-(f+Real.log 3)) ≤ tripleBlocker f h ∧
      0 < tripleBlocker f h ∧ tripleBlocker f h < 1 := by
  sorry

/-- Theorem 7 explicit finite-tree sample obstruction. Supplied proof-script target. -/
theorem finite_triple_obstruction (k M : ℕ) {f h δ : ℝ}
    (hM : 0 < M) (hf : 0 < f) (hh : Real.log 2 ≤ 3*h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-(tripleBlocker f h)^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(f+Real.log 3) := by
  sorry

/-- Corollary 8 prescribed positive-length transfer. Supplied proof-script target. -/
theorem fixed_length_transfer (k : ℕ) {H f F₀ Ff : ℝ}
    (hstar : 2/3 ≤ F₀) (hgap : |Ff-F₀| ≤ (k:ℝ)*H*f)
    (hsmall : (k:ℝ)*H*f ≤ 1/6) : 1/2 ≤ Ff := by
  sorry

/-- Corollary 8 perturbed confidence obstruction. Supplied proof-script target. -/
theorem perturbed_confidence_obstruction (k : ℕ) {p q β δ : ℝ}
    (hp0 : 0 ≤ p) (hperturb : p ≤ q+β) (hsmall : q+β ≤ 1/2)
    (hδ : 0 < δ) (hprob : (1-p)^k ≤ δ) :
    Real.log (1/δ) ≤ (k:ℝ)*(2*q+2*β) := by
  sorry

/-- Lemma 9 exact population-rate sum. Supplied source proof; compilation pending. -/
theorem balanced_budget_formula (r : ℕ) :
    2*balancedBudget r = 2*((2:ℝ)^r)^2-((r:ℝ)+2)*(2:ℝ)^r := by
  sorry

/-- Lemma 9 quadratic balanced budget. Supplied source proof; compilation pending. -/
theorem balanced_budget_bound (r : ℕ) : balancedBudget r ≤ ((2:ℝ)^r)^2 := by
  sorry

/-- Lemma 9 total Poisson intensity. Supplied source proof; compilation pending. -/
theorem balanced_hazard_small (r : ℕ) {f : ℝ} (hf : 0 ≤ f)
    (hfm : f*(2:ℝ)^r ≤ 1/32) :
    2*f*balancedBudget r ≤ (2:ℝ)^r/16 := by
  sorry

/-- Lemma 9 finite exponential-moment tail. Supplied source proof; compilation pending. -/
theorem finite_merger_tail {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (J : Ω → ℕ) {m : ℝ} (hm : 0 ≤ m)
    (hmgf : (∑ x, μ.weight x * Real.exp ((J x:ℝ)*Real.log 2)) ≤ Real.exp (m/16)) :
    eventMass μ (fun x => m/2 ≤ (J x:ℝ)) ≤ Real.exp (-m/4) := by
  sorry

/-- Theorem 10 persistent incompatible clade. Supplied source proof; compilation pending. -/
theorem crossing_clade_witness {α : Type*} [DecidableEq α]
    (U A C : Finset α) (a b c d : α)
    (haA : a ∈ A) (haC : a ∈ C) (hbA : b ∈ A) (hbC : b ∉ C)
    (hcA : c ∉ A) (hcC : c ∈ C) (hdU : d ∈ U) (hdA : d ∉ A) (hdC : d ∉ C) :
    ¬CompatibleSplitSides U A C := by
  sorry

/-- Theorem 10 lineage-count binomial denominator. Supplied source proof; compilation pending. -/
theorem balanced_binomial_embedding (a r s : ℕ) (har : a ≤ r) (has : a ≤ s) :
    (2*a).choose a ≤ (r+s).choose r := by
  sorry

/-- Theorem 10 rooted designated-half monophyly. Supplied source proof; compilation pending. -/
theorem balanced_monophyly_bound (a r s : ℕ) (ha : 1 ≤ a)
    (har : a ≤ r) (has : a ≤ s) (hr : r ≤ 2*a) (hs : s ≤ 2*a) :
    cladeFloor (r+s) r ≤ 32/(2:ℝ)^(2*a) := by
  sorry

/-- Theorem 10 three-event escape envelope. Supplied source proof; compilation pending. -/
theorem balanced_escape_bounds {m : ℝ} (hm : 32 ≤ m) :
    0 < balancedEscape m ∧ balancedEscape m ≤ 2*Real.exp (-m/4) ∧
      2*Real.exp (-m/4) < 1/2 := by
  sorry

/-- Theorem 10 independent-block event monotonicity. Supplied source proof; compilation pending. -/
theorem blocker_probability_monotone (k M : ℕ) {p q : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    1-(1-q^k)^M ≤ 1-(1-p^k)^M := by
  sorry

/-- Theorem 10 exponential sample obstruction. Supplied source proof; compilation pending. -/
theorem balanced_block_sample_bound (k M : ℕ) {m δ : ℝ}
    (hm : 32 ≤ m) (hM : 0 < M) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-(1-balancedEscape m)^k)^M ≤ δ) :
    Real.exp (m/4)/4 * Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ) := by
  sorry

/-- Lemma 11 elementary exponential waiting factor. Supplied source proof; compilation pending. -/
theorem absorption_waiting_factor {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9/4) :
    x/4 ≤ 1-Real.exp (-x) := by
  sorry

/-- Lemma 11 standard factorial lower bound. Supplied source proof; compilation pending. -/
theorem factorial_third_lower (q : ℕ) : ((q:ℝ)/3)^q ≤ (q.factorial:ℝ) := by
  sorry

/-- Theorem 12 confidence logarithm with finite block packing. Supplied source proof; compilation pending. -/
theorem packing_log_absorption (M : ℕ) {n m δ : ℝ}
    (hm : 32 ≤ m) (hM : 2 ≤ M) (hn : 0 < n)
    (hpack : n ≤ 3*m*(M:ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1/2) :
    Real.log (n/δ) ≤ 2*Real.exp (m/8) * Real.log ((M:ℝ)/(-Real.log (1-δ))) := by
  sorry

/-- Theorem 12 joint exponential lower scale. Supplied source proof; compilation pending. -/
theorem joint_scale_lower (k M : ℕ) {n m x δ : ℝ}
    (hm : 32 ≤ m) (hM : 2 ≤ M) (hn : 4*m ≤ n)
    (hpack : n ≤ 3*m*(M:ℝ)) (hx : x ≤ 64*m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1/2)
    (hfailure : 1-(1-(1-balancedEscape m)^k)^M ≤ δ) :
    Real.exp (x/512)/8 * Real.log (n/δ) ≤ (k:ℝ) := by
  sorry

/-- Theorem 12 minimum of the two exponential caps. Supplied source proof; compilation pending. -/
theorem joint_scale_upper {k n f L : ℝ} (hL : 0 ≤ L)
    (hn : k ≤ 2*Real.exp (2*n)*L) (hf : k ≤ 3*Real.exp (40/f)*L) (hn0 : 0 ≤ n) :
    k ≤ 3*Real.exp (40*min n (1/f))*L := by
  sorry

end BipartitionCoverChallenge
