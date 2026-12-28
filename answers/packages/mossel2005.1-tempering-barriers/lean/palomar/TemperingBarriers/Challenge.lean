module

public import Mathlib

/-! Definitions shared verbatim with the independent Palomar Challenge.
No construction of a phylogenetic likelihood, or proof of the published
Mossel--Vigoda likelihood estimates, is hidden in these definitions. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace TemperingBarriers

variable {I X W : Type*}

/-- Every replica lies in the same measurable basin. -/
def allIn (A : Set X) : Set (I → X) := Set.univ.pi (fun _ => A)

/-- One specified replica lies in the intermediate region; all other replicas
remain in the basin. The intermediate region will be disjoint from the basin. -/
def oneExit [DecidableEq I] (A C : Set X) (i : I) : Set (I → X) :=
  Set.univ.pi (fun j => if j = i then C else A)

/-- The possible destinations of a first local exit from `allIn A`. -/
def exitLayer [DecidableEq I] (A C : Set X) : Set (I → X) :=
  ⋃ i, oneExit A C i

/-- A permitted elementary transition: an arbitrary coordinate permutation,
or a move of exactly one coordinate along `R` (which may also leave it unchanged).
This permits arbitrary changes of continuous parameters within one replica. -/
def replicaStep (R : X → X → Prop) (x y : I → X) : Prop :=
  (∃ σ : Equiv.Perm I, ∀ i, y i = x (σ i)) ∨
  (∃ i, R (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j)

/-- A state event pulled back to a trajectory probability space. -/
def atTime (Y : ℕ → W → X) (S : Set X) (t : ℕ) : Set W :=
  (Y t) ⁻¹' S

/-- Probability of an event after conditioning on a positive-probability event.
The positivity hypothesis is imposed by every theorem using this definition. -/
def conditionalEvent [MeasurableSpace W] (μ : Measure W) (S H : Set W) : ℝ :=
  μ.real (S ∩ H) / μ.real S

/-- Unnormalized joint-state mass at inverse temperature beta. For likelihood
tempering, `q` is the prior density. For posterior-density tempering, `q` is
the prior density raised to beta, in the fixed parameter coordinates. -/
def temperedMass [MeasurableSpace X] (m : Measure X)
    (ell q : X → ℝ) (beta : ℝ) (S : Set X) : ℝ :=
  ∫ x in S, Real.exp (beta * ell x) * q x ∂m

/-- The fifteen labelled unrooted binary topologies on five leaves. A topology
is encoded by its unordered pair of disjoint cherries. -/
abbrev Tree5 := Fin 15

def cherries (t : Tree5) : Finset (Finset (Fin 5)) :=
  ![{{1, 2}, {3, 4}}, {{1, 3}, {2, 4}}, {{1, 4}, {2, 3}},
    {{0, 2}, {3, 4}}, {{0, 3}, {2, 4}}, {{0, 4}, {2, 3}},
    {{0, 1}, {3, 4}}, {{0, 3}, {1, 4}}, {{0, 4}, {1, 3}},
    {{0, 1}, {2, 4}}, {{0, 2}, {1, 4}}, {{0, 4}, {1, 2}},
    {{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}] t

/-- Quartet split after deleting a leaf, stored as its two unordered blocks. -/
def deleteLeaf (t : Tree5) (v : Fin 5) : Finset (Finset (Fin 5)) :=
  ((cherries t).filter (fun c => v ∉ c)).biUnion
    (fun c => {c, (Finset.univ.erase v) \ c})

/-- On five leaves this is the SPR/TBR graph: either an unchanged cherry is
retained, or pruning and regrafting one leaf retains the other quartet.
The graph correspondence is the elementary tree fact used in the paper. -/
def adjacent5 (s t : Tree5) : Prop :=
  s ≠ t ∧ ((cherries s ∩ cherries t).Nonempty ∨
    ∃ v : Fin 5, deleteLeaf s v = deleteLeaf t v)

/-- Mossel--Vigoda's first peak, ((1,2),3,(4,5)), with labels shifted to 0--4. -/
def peakOne : Tree5 := 6

/-- Their second peak in the Annals article: ((1,5),3,(2,4)). -/
def peakTwo : Tree5 := 8

end TemperingBarriers
-- END SHARED DEFINITIONS

namespace TemperingBarriersChallenge
open TemperingBarriers MeasureTheory Set
open scoped BigOperators
variable {I X W : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace X] [MeasurableSpace W]

/-- Lemma 4.1; intentional specification hole. -/
theorem fifteen_distinct_encodings :
    (Finset.univ.image cherries).card = 15 := by
  sorry

/-- Lemma 4.1; intentional specification hole. -/
theorem peaks_not_adjacent :
    peakOne ≠ peakTwo ∧ ¬ adjacent5 peakOne peakTwo ∧ ¬ adjacent5 peakTwo peakOne := by
  sorry

/-- Lemma 4.1; intentional specification hole. -/
theorem topology_exit {X T : Type*} (top : X → T) (G : T → T → Prop)
    {a b : T} (hab : a ≠ b) (hno : ¬ G a b)
    {x y : X} (hx : top x = a)
    (hm : top x = top y ∨ G (top x) (top y)) (hy : top y ≠ a) :
    top y ≠ a ∧ top y ≠ b := by
  sorry

/-- Lemma 2.1; intentional specification hole. -/
theorem permutation_preserves_allIn {A : Set X} {x y : I → X}
    (hx : x ∈ allIn A) (σ : Equiv.Perm I) (hy : ∀ i, y i = x (σ i)) :
    y ∈ allIn A := by
  sorry

/-- Lemma 2.1; intentional specification hole. -/
theorem replica_exit [DecidableEq I] {A C : Set X} {R : X → X → Prop}
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    {x y : I → X} (hxy : replicaStep R x y)
    (hx : x ∈ allIn A) (hy : y ∉ allIn A) : y ∈ exitLayer A C := by
  sorry

/-- Lemma 2.2; intentional specification hole. -/
theorem allIn_mass (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)] (A : Set X) :
    (Measure.pi ν).real (allIn A) = ∏ i, (ν i).real A := by
  sorry

/-- Lemma 2.2; intentional specification hole. -/
theorem exitLayer_mass_bound (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    {A C : Set X} {r : I → ℝ} (hr : ∀ i, (ν i).real C ≤ r i * (ν i).real A) :
    (Measure.pi ν).real (exitLayer A C) ≤
      (∑ i, r i) * (Measure.pi ν).real (allIn A) := by
  sorry

/-- Lemma 2.2; intentional specification hole. -/
theorem choose_cold_peak (ν : Measure X) [IsProbabilityMeasure ν]
    {A B : Set X} (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    ν.real A ≤ 1 / 2 ∨ ν.real B ≤ 1 / 2 := by
  sorry

/-- Lemma 2.3; intentional specification hole. -/
theorem trajectory_escape (μ : Measure W) [IsFiniteMeasure μ]
    (A E : ℕ → Set W) (q : ℝ)
    (hstep : ∀ n, A n \ A (n + 1) ⊆ E (n + 1))
    (hE : ∀ n, μ.real (E (n + 1)) ≤ q * μ.real (A 0))
    (n : ℕ) : μ.real (A 0 \ A n) ≤ (n : ℝ) * q * μ.real (A 0) := by
  sorry

/-- Lemma 2.3; intentional specification hole. -/
theorem conditional_survival (μ : Measure W) [IsFiniteMeasure μ]
    (A E : ℕ → Set W) (q : ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hp : 0 < μ.real (A 0))
    (hstep : ∀ n, A n \ A (n + 1) ⊆ E (n + 1))
    (hE : ∀ n, μ.real (E (n + 1)) ≤ q * μ.real (A 0))
    (n : ℕ) :
    1 - (n : ℝ) * q ≤ conditionalEvent μ (A 0) (A n) := by
  sorry

/-- Theorem 2.4; intentional specification hole. -/
theorem coupled_cold_bias (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (Y : ℕ → W → I → X) (A C : Set X) (R : X → X → Prop) (r : I → ℝ)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n))
    (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep R (Y n ω) (Y (n + 1) ω))
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    (hr : ∀ i, (ν i).real C ≤ r i * (ν i).real A)
    (hp : 0 < ∏ i, (ν i).real A)
    (cold : I) (hcold : (ν cold).real A ≤ 1 / 2) (n : ℕ) :
    1 / 2 - (n : ℝ) * (∑ i, r i) ≤
      conditionalEvent μ (atTime Y (allIn A) 0)
        (atTime Y {x | x cold ∈ A} n) - (ν cold).real A := by
  sorry

/-- Lemma 3.1; intentional specification hole. -/
theorem integrated_tempering_gap (m : Measure X) (ell q : X → ℝ)
    {beta L U : ℝ} {D A C : Set X}
    (hbeta : 0 ≤ beta) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (hsub : D ⊆ A) (hq : ∀ x, 0 ≤ q x)
    (hL : ∀ x ∈ D, L ≤ ell x) (hU : ∀ x ∈ C, ell x ≤ U)
    (hqD : IntegrableOn q D m) (hqC : IntegrableOn q C m)
    (hfA : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) A m)
    (hfC : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) C m)
    (hp : 0 < ∫ x in D, q x ∂m) :
    temperedMass m ell q beta C ≤
      (((∫ x in C, q x ∂m) / (∫ x in D, q x ∂m)) *
        Real.exp (beta * (U - L))) * temperedMass m ell q beta A := by
  sorry

/-- Lemma 3.1; intentional specification hole. -/
theorem normalization_preserves_gap {a c r Z : ℝ} (hZ : 0 < Z) (h : c ≤ r * a) :
    c / Z ≤ r * (a / Z) := by
  sorry

/-- Lemma 3.2; intentional specification hole. -/
theorem prior_power_envelope {x beta : ℝ} (hx : 0 ≤ x)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    min 1 x ≤ x ^ beta ∧ x ^ beta ≤ 1 + x := by
  sorry

/-- Lemma 3.2; intentional specification hole. -/
theorem prior_power_integrals (m : Measure X) [IsFiniteMeasure m]
    (rho : X → ℝ) {beta eps : ℝ} {C D : Set X}
    (hrho : ∀ x, 0 ≤ rho x) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hpatch : ∀ x ∈ D, eps ≤ rho x)
    (hrC : IntegrableOn rho C m)
    (hpC : IntegrableOn (fun x => rho x ^ beta) C m)
    (hpD : IntegrableOn (fun x => rho x ^ beta) D m) :
    (∫ x in C, rho x ^ beta ∂m) ≤ m.real C + ∫ x in C, rho x ∂m ∧
      min 1 eps * m.real D ≤ ∫ x in D, rho x ^ beta ∂m := by
  sorry

/-- Theorem 3.3; intentional specification hole. -/
theorem sum_temperature_bound {beta : I → ℝ} {b gap K : ℝ}
    (hb : ∀ i, b ≤ beta i) (hgap : 0 ≤ gap) (hK : 0 ≤ K) :
    (∑ i, K * Real.exp (-(beta i) * gap)) ≤
      (Fintype.card I : ℝ) * K * Real.exp (-b * gap) := by
  sorry

/-- Theorem 3.3; intentional specification hole. -/
theorem coupled_cold_bias_exponential (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (Y : ℕ → W → I → X) (A C : Set X) (R : X → X → Prop) (beta : I → ℝ)
    {b gap K : ℝ} (hb : ∀ i, b ≤ beta i) (hgap : 0 ≤ gap) (hK : 0 ≤ K)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n))
    (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep R (Y n ω) (Y (n + 1) ω))
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    (hr : ∀ i, (ν i).real C ≤
      (K * Real.exp (-(beta i) * gap)) * (ν i).real A)
    (hp : 0 < ∏ i, (ν i).real A)
    (cold : I) (hcold : (ν cold).real A ≤ 1 / 2) (n : ℕ) :
    1 / 2 - (n : ℝ) * (Fintype.card I : ℝ) * K * Real.exp (-b * gap) ≤
      conditionalEvent μ (atTime Y (allIn A) 0)
        (atTime Y {x | x cold ∈ A} n) - (ν cold).real A := by
  sorry

/-- Corollary 3.4; intentional specification hole. -/
theorem temperature_resource_bound {d t c x : ℝ}
    (hlow : 1 / 2 - t * c * Real.exp (-x) ≤ d) (hclose : d ≤ 1 / 4) :
    x ≤ Real.log (4 * t * c) := by
  sorry

end TemperingBarriersChallenge
