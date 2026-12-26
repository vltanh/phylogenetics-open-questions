module
public import F81Alignment.GTRDefinitions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs

@[expose] public section
noncomputable section
namespace F81Alignment
inductive Tree (τ : Type) where
  | leaf : τ → Tree τ
  | fork : Tree τ → Tree τ → Tree τ
  | edge : ℝ → Tree τ → Tree τ
namespace Tree
variable {τ : Type}
def Valid : Tree τ → Prop
  | .leaf _ => True
  | .fork l r => l.Valid ∧ r.Valid
  | .edge p t => 0 ≤ p ∧ p ≤ 1 ∧ t.Valid

def leaves : Tree τ → List τ
  | .leaf i => [i]
  | .fork l r => l.leaves ++ r.leaves
  | .edge _ t => t.leaves

def zero : Tree τ → Tree τ
  | .leaf i => .leaf i
  | .fork l r => .fork l.zero r.zero
  | .edge _ t => .edge 1 t.zero
end Tree

structure Stationary (σ : Type) [Fintype σ] where
  prob : σ → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  total : ∑ a, prob a = 1

variable {τ σ : Type} [Fintype σ] [DecidableEq σ]

/-- Equal-input transition: copy the parent or independently draw from π. -/
def transition (π : Stationary σ) (p : ℝ) (a b : σ) : ℝ :=
  p * (if a = b then 1 else 0) + (1 - p) * π.prob b

/-- Standard pruning likelihood. A gap is missing data. -/
def conditional (π : Stationary σ) (c : τ → Option σ) : Tree τ → σ → ℝ
  | .leaf i, a => if c i = none ∨ c i = some a then 1 else 0
  | .fork l r, a => conditional π c l a * conditional π c r a
  | .edge p t, a => p * conditional π c t a +
      (1 - p) * ∑ b, π.prob b * conditional π c t b

def siteLikelihood (π : Stationary σ) (c : τ → Option σ) (t : Tree τ) : ℝ :=
  ∑ a, π.prob a * conditional π c t a

def seen (c : τ → Option σ) (t : Tree τ) : Finset σ :=
  (t.leaves.filterMap c).toFinset

def splitBound (π : Stationary σ) (c : τ → Option σ) (t : Tree τ) : ℝ :=
  ∏ a ∈ seen c t, π.prob a

abbrev Alignment (τ σ : Type) := List (τ → Option σ)
def row (A : Alignment τ σ) (i : τ) : List σ := A.filterMap (fun c => c i)
def likelihood (π : Stationary σ) (A : Alignment τ σ) (t : Tree τ) : ℝ :=
  (A.map (fun c => siteLikelihood π c t)).prod

def splitColumn (alphabet : List σ) (c : τ → Option σ) : Alignment τ σ :=
  alphabet.map (fun a i => if c i = some a then some a else none)
def split (alphabet : List σ) (A : Alignment τ σ) : Alignment τ σ :=
  A.flatMap (splitColumn alphabet)
/-- A conventional alignment column contains an observation in at least one taxon. -/
def ObservedColumn (c : τ → Option σ) : Prop := ∃ i, c i ≠ none

def HasNoAllGapColumns (A : Alignment τ σ) : Prop := ∀ c ∈ A, ObservedColumn c

/-- Remove entirely gapped columns; the alphabet and taxon set need not be enumerated. -/
def trim (A : Alignment τ σ) : Alignment τ σ := by
  classical
  exact A.filter (fun c => decide (ObservedColumn c))

def Covers (t : Tree τ) : Prop := ∀ i, i ∈ t.leaves
def Fits (A : Alignment τ σ) (data : τ → List σ) : Prop := ∀ i, row A i = data i

def IsLikelihoodBound (π : Stationary σ) (data : τ → List σ)
    (topology : Tree τ) (M : ℝ) : Prop :=
  ∀ (A : Alignment τ σ) (t : Tree τ), Fits A data → t.Valid →
    t.zero = topology.zero → likelihood π A t ≤ M

end F81Alignment

-- END SHARED DEFINITIONS

namespace F81AlignmentChallenge
open F81Alignment
variable {τ σ : Type} [Fintype σ] [DecidableEq σ]

theorem site_split_bound (π : Stationary σ) (c : τ → Option σ) (t : F81Alignment.Tree τ)
    (ht : t.Valid) : siteLikelihood π c t ≤ splitBound π c t := by
  sorry

theorem universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : F81Alignment.Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    (∀ i, row (split alphabet A) i = row A i) ∧
      likelihood π A t ≤ likelihood π (split alphabet A) u.zero := by
  sorry

theorem trimmed_universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : F81Alignment.Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    HasNoAllGapColumns (trim (split alphabet A)) ∧
      (∀ i, row (trim (split alphabet A)) i = row A i) ∧
      likelihood π A t ≤ likelihood π (trim (split alphabet A)) u.zero := by
  sorry

theorem topology_bounds_iff (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : F81Alignment.Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    IsLikelihoodBound π data t M ↔ IsLikelihoodBound π data u M := by
  sorry

theorem profiled_bounds_iff (frequencies : Set (Stationary σ)) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : F81Alignment.Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    (∀ π ∈ frequencies, IsLikelihoodBound π data t M) ↔
      (∀ π ∈ frequencies, IsLikelihoodBound π data u M) := by
  sorry

theorem bounds_iff_no_allgap (π : Stationary σ) (data : τ → List σ)
    (topology : F81Alignment.Tree τ) (M : ℝ) :
    IsLikelihoodBound π data topology M ↔
      ∀ (A : Alignment τ σ) (t : F81Alignment.Tree τ), Fits A data → HasNoAllGapColumns A →
        t.Valid → t.zero = topology.zero → likelihood π A t ≤ M := by
  sorry

theorem finite_weighted_mixture_bound {ι : Type} [Fintype ι]
    (π : Stationary σ) (c : τ → Option σ) (weights : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hws : ∑ i, weights i = 1)
    (trees : ι → F81Alignment.Tree τ) (hv : ∀ i, (trees i).Valid) (hc : ∀ i, Covers (trees i))
    (u : F81Alignment.Tree τ) (hu : Covers u) :
    (∑ i, weights i * siteLikelihood π c (trees i)) ≤ splitBound π c u := by
  sorry

end F81AlignmentChallenge


namespace GTRAlignmentChallenge
open GTRAlignment

theorem raw_pair_bound (G : Generator) (t : NNReal) (a b : State) (hab : a ≠ b) :
    G.freq.prob a * G.transition t a b ≤
      G.freq.prob a * G.freq.prob b / (G.freq.prob a + G.freq.prob b) := by
  sorry

theorem raw_wrong_quartet_bound (G : Generator) (l : QuartetLengths)
    (A : Alignment) (hf : Fits A) : G.pruningLikelihood l A ≤ 15 / 1024 := by
  sorry

theorem raw_witness_score_lower :
    (253 / 2048 : ℝ) ^ 2 * (255 / 256) ^ 8 ≤ witnessRawScore := by
  sorry

theorem raw_optimization_bounds_differ :
    (∀ (G : Generator) (l : QuartetLengths) (A : Alignment),
      Fits A → G.pruningLikelihood l A ≤ 15 / 1024) ∧
    Fits witnessAlignment ∧ NoAllGapColumns witnessAlignment ∧
    (∀ a, 0 < witnessFrequencies a) ∧ (∑ a, witnessFrequencies a) = 1 ∧
    (∀ a b : State, a ≠ b → 0 < K2P.rates a b) ∧
    (∀ a, ∑ b, K2P.rates a b = 0) ∧
    (∀ a b, K2P.rates a b = K2P.rates b a) ∧
    0 < witnessCentral ∧ 0 < witnessPendant ∧ 15 / 1024 < witnessRawScore := by
  sorry

end GTRAlignmentChallenge
