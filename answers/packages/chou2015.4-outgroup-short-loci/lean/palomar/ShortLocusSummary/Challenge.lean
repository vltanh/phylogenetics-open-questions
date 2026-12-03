module

public import Mathlib

@[expose] public section

noncomputable section

namespace ShortLocusSummaryChallenge

open scoped BigOperators
open MeasureTheory

attribute [local instance] Classical.propDecidable

abbrev Taxon := Fin 4
abbrev Quartet := Fin 3
abbrev Locus (L : ℕ) := Fin L → Taxon → Bool

/-- Codes 0, 1 and 2 are ab|cd, ac|bd and ad|bc. -/
def mate (q : Quartet) (i : Taxon) : Taxon :=
  if q = 0 then (if i.val % 2 = 0 then i + 1 else i - 1)
  else if q = 1 then i + 2
  else 3 - i

def astralScore (p : Quartet → ℝ) (q : Quartet) : ℝ := p q

def internodeDistance (p : Quartet → ℝ) (i j : Taxon) : ℝ :=
  if i = j then 0 else 2 - ∑ q : Quartet, if mate q i = j then p q else 0

def njCriterion (p : Quartet → ℝ) (i j : Taxon) : ℝ :=
  2 * internodeDistance p i j -
    (∑ k : Taxon, internodeDistance p i k) -
    (∑ k : Taxon, internodeDistance p j k)

def quartetMass (t : ℝ) (candidate observed : Quartet) : ℝ :=
  if candidate = observed then 1 - (2 / 3 : ℝ) * Real.exp (-t)
  else (1 / 3 : ℝ) * Real.exp (-t)

def tripletObjective (p : ℝ) (t : ℝ) : ℝ :=
  p * Real.log (quartetMass t 0 0) + (1 - p) * Real.log (quartetMass t 0 1)

def ingroupProfile (p : ℝ) : ℝ :=
  sSup (Set.range (fun t : {x : ℝ // 0 ≤ x} => tripletObjective p t))

/-- Four pendant edges and the internal edge are possible roots. -/
inductive RootEdge
  | pendant (taxon : Taxon)
  | internal
  deriving DecidableEq

/-- The outside leaf and internal length on the triple omitting omit.
For a pendant root, the length t is the ingroup edge and s is its stem.
For an internal root, t is the edge on the side containing a. -/
def candidateTriple
    (q : Quartet) (root : RootEdge) (t s : ℝ) (omit : Taxon) : Taxon × ℝ :=
  match root with
  | .pendant r =>
    if r = omit then (mate q r, t)
    else (r, if mate q r = omit then s + t else s)
  | .internal =>
    (mate q omit, if omit = 0 ∨ omit = mate q 0 then s else t)

def inputTripleOutside (q : Quartet) (omit : Taxon) : Taxon :=
  if omit = 3 then mate q 3 else 3

def fullObjective
    (p : Quartet → ℝ) (candidate : Quartet) (root : RootEdge) (t s : ℝ) : ℝ :=
  ∑ omit : Taxon, ∑ observed : Quartet,
    let triple := candidateTriple candidate root t s omit
    let prob := if inputTripleOutside observed omit = triple.1
      then 1 - (2 / 3 : ℝ) * Real.exp (-triple.2)
      else (1 / 3 : ℝ) * Real.exp (-triple.2)
    p observed * Real.log prob

def fullProfile (p : Quartet → ℝ) (candidate : Quartet) (root : RootEdge) : ℝ :=
  sSup (Set.range (fun lengths : {x : ℝ // 0 ≤ x} × {x : ℝ // 0 ≤ x} =>
    fullObjective p candidate root lengths.1 lengths.2))

def isLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

noncomputable def totalVariation {α : Type*} [Fintype α] (p r : α → ℝ) : ℝ :=
  (∑ a, |p a - r a|) / 2

def pushLaw {α β : Type*} [Fintype α]
    (p : α → ℝ) (kernel : α → β → ℝ) (b : β) : ℝ :=
  ∑ a, p a * kernel a b

def parity (x y : Bool) : Bool := if x then !y else y

def bitMass (p : ℝ) (bit : Bool) : ℝ := if bit then p else 1 - p

/-- Edge indices 0 through 3 are pendant and 4 is internal.
The simulated root is at the internal vertex on the a side. -/
def unrootedLeafBits (q : Quartet) (ω : Bool × (Fin 5 → Bool)) (i : Taxon) : Bool :=
  let vertex := if i = 0 ∨ i = mate q 0 then ω.1 else parity ω.1 (ω.2 4)
  parity vertex (ω.2 (Fin.castLE (by decide : 4 ≤ 5) i))

def unrootedSite (q : Quartet) (p : Fin 5 → ℝ) (x : Taxon → Bool) : ℝ :=
  ∑ ω : Bool × (Fin 5 → Bool),
    if unrootedLeafBits q ω = x then
      (1 / 2 : ℝ) * ∏ e : Fin 5, bitMass (p e) (ω.2 e)
    else 0

def unrootedLocus {L : ℕ} (q : Quartet) (p : Fin 5 → ℝ) (x : Locus L) : ℝ :=
  ∏ j : Fin L, unrootedSite q p (x j)

def mlProfile {L : ℕ} (q : Quartet) (x : Locus L) : ℝ :=
  sSup {v : ℝ | ∃ p : Fin 5 → ℝ, (∀ e, 0 ≤ p e ∧ p e ≤ 1 / 2) ∧
    v = unrootedLocus q p x}

noncomputable def mlTies {L : ℕ} (x : Locus L) : Finset Quartet := by
  classical
  exact Finset.univ.filter (fun q => ∀ r, mlProfile r x ≤ mlProfile q x)

noncomputable def inferLaw {L : ℕ} (x : Locus L) (q : Quartet) : ℝ :=
  if q ∈ mlTies x then 1 / ((mlTies x).card : ℝ) else 0

def cfnFlip (length : ℝ) : ℝ := (1 - Real.exp (-2 * length)) / 2

/-- Edges are a-v, b-v, c-w, d-root, v-w and w-root in that order. -/
def rootedLeafBits (ω : Bool × (Fin 6 → Bool)) (i : Taxon) : Bool :=
  let w := parity ω.1 (ω.2 5)
  let v := parity w (ω.2 4)
  if i = 0 then parity v (ω.2 0)
  else if i = 1 then parity v (ω.2 1)
  else if i = 2 then parity w (ω.2 2)
  else parity ω.1 (ω.2 3)

def rootedSite (λe : Fin 6 → ℝ) (x : Taxon → Bool) : ℝ :=
  ∑ ω : Bool × (Fin 6 → Bool),
    if rootedLeafBits ω = x then
      (1 / 2 : ℝ) * ∏ e : Fin 6, bitMass (cfnFlip (λe e)) (ω.2 e)
    else 0

def rootedLocus {L : ℕ} (λe : Fin 6 → ℝ) (x : Locus L) : ℝ :=
  ∏ j : Fin L, rootedSite λe (x j)

def felsensteinLength (ρ : ℝ) (e : Fin 6) : ℝ :=
  let length := fun p : ℝ => -(Real.log (1 - 2 * p)) / 2
  if e = 0 ∨ e = 2 then length ρ
  else if e = 3 ∨ e = 5 then length (ρ ^ 3) / 2
  else length (ρ ^ 3)

/-- The delays of v, w and the root are expressed in substitution units
in their ancestral populations. -/
def displacedLength (λe : Fin 6 → ℝ) (delay : Fin 3 → ℝ) (e : Fin 6) : ℝ :=
  λe e + (if e = 0 ∨ e = 1 then delay 0
    else if e = 2 then delay 1
    else if e = 3 then delay 2
    else if e = 4 then delay 1 - delay 0
    else delay 2 - delay 1)

/-- Joint law of an MSC genealogy's success event and alignment.
The event asks for all three coalescences within h. The bad-event
law is left arbitrary because the estimate is uniform over it. -/
structure MSCWindow (L : ℕ) (λe : Fin 6 → ℝ) (h κ : ℝ) where
  delays : Measure (Fin 3 → ℝ)
  delayProbability : IsProbabilityMeasure delays
  delaySupport : ∀ᵐ d ∂delays, ∀ i, 0 ≤ d i ∧ d i ≤ h
  badLocus : Locus L → ℝ
  badLaw : isLaw badLocus

def MSCWindow.locusMass {L : ℕ} {λe : Fin 6 → ℝ} {h κ : ℝ}
    (w : MSCWindow L λe h κ) (x : Locus L) : ℝ :=
  let good := (1 - Real.exp (-κ * h)) ^ 3
  good * (∫ d, rootedLocus (displacedLength λe d) x ∂w.delays) +
    (1 - good) * w.badLocus x

def strictMode (p : Quartet → ℝ) (mode : Quartet) : Prop :=
  ∀ q : Quartet, q ≠ mode → p q < p mode

def counts {m : ℕ} (sample : Fin m → Quartet) (q : Quartet) : ℕ :=
  (Finset.univ.filter (fun j => sample j = q)).card

def sampleError {m : ℕ} (p : Fin m → Quartet → ℝ) (target : Quartet) : ℝ :=
  ∑ sample : Fin m → Quartet,
    if ∃ q : Quartet, q ≠ target ∧ counts sample target ≤ counts sample q
    then ∏ j : Fin m, p j (sample j) else 0

def mismatch (joint : Quartet → Quartet → ℝ) : ℝ :=
  ∑ q : Quartet, ∑ r : Quartet, if r = q then 0 else joint q r

def firstMarginal (joint : Quartet → Quartet → ℝ) (q : Quartet) : ℝ :=
  ∑ r : Quartet, joint q r

def secondMarginal (joint : Quartet → Quartet → ℝ) (r : Quartet) : ℝ :=
  ∑ q : Quartet, joint q r

theorem mode_equivalence
    (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) (hq : strictMode p q) :
    (∀ r, r ≠ q → astralScore p r < astralScore p q) ∧
    (∀ i j : Taxon, i ≠ j →
      ((∀ a b : Taxon, a ≠ b → njCriterion p i j ≤ njCriterion p a b)
        ↔ mate q i = j)) ∧
    (∀ r, r ≠ q → ingroupProfile (p r) < ingroupProfile (p q)) ∧
    (∀ r root, (r, root) ≠ (q, RootEdge.pendant 3) →
      fullProfile p r root < fullProfile p q (.pendant 3)) := by
  sorry

theorem rooting_preserves_law
    {L : ℕ} (lengths : Fin 6 → ℝ) (hpos : ∀ e, 0 ≤ lengths e)
    (x : Locus L) :
    rootedLocus lengths x =
      unrootedLocus 0 (fun e =>
        if e = 3 then cfnFlip (lengths 3 + lengths 5)
        else cfnFlip (lengths (Fin.castLE (by decide : 5 ≤ 6) e))) x := by
  sorry

theorem coalescent_window_bound
    {L : ℕ} {lengths : Fin 6 → ℝ} {h κ : ℝ}
    (hpos : ∀ e, 0 < lengths e) (hh : 0 < h) (hκ : 0 < κ)
    (hinternal : h < lengths 4 ∧ h < lengths 5)
    (window : MSCWindow L lengths h κ) :
    totalVariation window.locusMass (rootedLocus lengths)
      ≤ 3 * Real.exp (-κ * h) + 12 * (L : ℝ) * h := by
  sorry

/-- Published strict CFN maximum-likelihood gap at each fixed length,
combined over finitely many lengths. -/
theorem felsenstein_uniform
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ ρ g : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < g ∧
      ∀ L : ℕ, 1 ≤ L → L ≤ B → ∀ q : Quartet, q ≠ 1 →
        g ≤ pushLaw (rootedLocus (felsensteinLength ρ) : Locus L → ℝ)
            inferLaw 1 -
          pushLaw (rootedLocus (felsensteinLength ρ) : Locus L → ℝ)
            inferLaw q := by
  sorry

/-- Finite-sample Hoeffding estimate for independent categorical laws. -/
theorem sample_margin
    {m : ℕ} (p : Fin m → Quartet → ℝ) (hp : ∀ j, isLaw (p j))
    (target : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ j q, q ≠ target → δ ≤ p j target - p j q) :
    sampleError p target ≤ 2 * Real.exp (-(m : ℝ) * δ^2 / 2) := by
  sorry

theorem uniform_schedule_counterexample
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ ρ h κ δ : ℝ,
      0 < ρ ∧ ρ < 1 / 2 ∧ 0 < h ∧ 0 < κ ∧ 0 < δ ∧
      h < felsensteinLength ρ 4 ∧ h < felsensteinLength ρ 5 ∧
      ∀ (m : ℕ) (lengths : Fin m → ℕ),
        (∀ j, 1 ≤ lengths j ∧ lengths j ≤ B) →
        ∀ (windows : ∀ j, MSCWindow (lengths j) (felsensteinLength ρ) h κ),
          sampleError (fun j => pushLaw (windows j).locusMass inferLaw) 1
            ≤ 2 * Real.exp (-(m : ℝ) * δ^2 / 2) := by
  sorry

/-- The exponential bound implies eventual correct selection of the
specified mode under any sequence law with the stated prefix bounds. -/
theorem eventual_mode
    (law : Measure (ℕ → Quartet)) [IsProbabilityMeasure law]
    (target : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (bound : ∀ m : ℕ,
      law {sample | ∃ q : Quartet, q ≠ target ∧
        counts (fun j : Fin m => sample j.val) target ≤
          counts (fun j : Fin m => sample j.val) q}
      ≤ ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * δ^2 / 2))) :
    ∀ᵐ sample ∂law, ∃ first : ℕ, ∀ m : ℕ, first ≤ m →
      ∀ q : Quartet, q ≠ target →
        counts (fun j : Fin m => sample j.val) q <
          counts (fun j : Fin m => sample j.val) target := by
  sorry

theorem recovery_margin
    {m : ℕ} (joint : Fin m → Quartet → Quartet → ℝ)
    (hjoint : ∀ j, isLaw (fun p : Quartet × Quartet => joint j p.1 p.2))
    (target : Quartet) (t err : ℝ) (ht : 0 < t)
    (he : 2 * err < 1 - Real.exp (-t))
    (htrue : ∀ j, firstMarginal (joint j) = quartetMass t target)
    (herror : ∀ j, mismatch (joint j) ≤ err) :
    sampleError (fun j => secondMarginal (joint j)) target ≤
      2 * Real.exp (-(m : ℝ) * (1 - Real.exp (-t) - 2 * err)^2 / 2) := by
  sorry

theorem sharp_margin
    (t : ℝ) (ht : 0 < t) (target rival : Quartet) (hne : rival ≠ target) :
    ∃ joint : Quartet → Quartet → ℝ,
      isLaw (fun p : Quartet × Quartet => joint p.1 p.2) ∧
      firstMarginal joint = quartetMass t target ∧
      mismatch joint = (1 - Real.exp (-t)) / 2 ∧
      secondMarginal joint target = secondMarginal joint rival ∧
      (∀ q, q ≠ target → q ≠ rival →
        secondMarginal joint q < secondMarginal joint target) := by
  sorry

end ShortLocusSummaryChallenge
