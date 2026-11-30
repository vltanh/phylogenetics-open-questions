module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Self-contained definitions copied verbatim into the Palomar challenge. -/

namespace TropicalConsensus
open Finset Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def peak (x : ι → ℝ) : ℝ := univ.sup' univ_nonempty x

def shift (x : ι → ℝ) (c : ℝ) : ι → ℝ := fun i => x i + c

noncomputable def tropicalDist (x y : ι → ℝ) : ℝ :=
  peak (fun i => x i - y i) + peak (fun i => y i - x i)

/-- A nonempty closed max-plus convex set, in ordinary coordinates. -/
structure MaxPlusSet (ι : Type*) where
  carrier : Set (ι → ℝ)
  nonempty : carrier.Nonempty
  closed : IsClosed carrier
  sup_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  shift_mem : ∀ {x}, x ∈ carrier → ∀ c, shift x c ∈ carrier

/-- Canonical order projection, specified independently of its existence proof. -/
noncomputable def project (U : MaxPlusSet ι) (x : ι → ℝ) : ι → ℝ :=
  Classical.epsilon (fun g => IsGreatest {y | y ∈ U.carrier ∧ y ≤ x} g)

variable {σ : Type*} [Fintype σ] [Nonempty σ]

noncomputable def loss (v : σ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ s, tropicalDist x (v s)

def IsFW (v : σ → ι → ℝ) (x : ι → ℝ) : Prop := ∀ y, loss v x ≤ loss v y

/-- The greatest normalized ambient optimum, specified independently of its existence proof. -/
noncomputable def greatestFW (v : σ → ι → ℝ) : ι → ℝ :=
  Classical.epsilon (fun g => IsGreatest {x | IsFW v x ∧ x ≤ 0} g)

/-- The canonical symmetric tropical consensus in a closed max-plus convex domain. -/
noncomputable def consensus (U : MaxPlusSet ι) (v : σ → ι → ℝ) : ι → ℝ :=
  project U (greatestFW v)

/-- The max-tropical convex hull, with ordinary finite real coefficients. -/
def InHull (v : σ → ι → ℝ) (x : ι → ℝ) : Prop :=
  ∃ a : σ → ℝ, ∀ i, x i = peak (fun s => v s i + a s)

/-- Explicit canonical projection onto the sample's tropical convex hull. -/
noncomputable def hullProject (v : σ → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => peak (fun s => v s i - peak (fun j => v s j - x j))

/-- The proposed symmetric tropical consensus rule. -/
noncomputable def hullConsensus (v : σ → ι → ℝ) : ι → ℝ :=
  hullProject v (greatestFW v)

/-- The linear inequalities representing the range of each residual vector. -/
def LPBounds (v : σ → ι → ℝ) (x : ι → ℝ) (hi lo : σ → ℝ) : Prop :=
  ∀ s i, lo s ≤ x i - v s i ∧ x i - v s i ≤ hi s

def LPCost (hi lo : σ → ℝ) : ℝ := ∑ s, (hi s - lo s)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered off-diagonal entries. Symmetry is imposed explicitly below. -/
abbrev PairCoord (α : Type*) := {p : α × α // p.1 ≠ p.2}

def pairCoord (a b : α) (h : a ≠ b) : PairCoord α := ⟨(a, b), h⟩

instance [Nontrivial α] : Nonempty (PairCoord α) := by
  obtain ⟨a, b, h⟩ := exists_pair_ne α
  exact ⟨pairCoord a b h⟩

/-- Real ultrametric coordinates modulo common additive shifts; diagonal entries are omitted. -/
def IsUltrametric (x : PairCoord α → ℝ) : Prop :=
  (∀ a b (h : a ≠ b), x (pairCoord a b h) = x (pairCoord b a h.symm)) ∧
  ∀ a b c (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    x (pairCoord a b hab) ≤ max (x (pairCoord a c hac)) (x (pairCoord b c hbc))

def pairPerm (p : Equiv.Perm α) : Equiv.Perm (PairCoord α) where
  toFun q := ⟨(p q.1.1, p q.1.2), fun h => q.2 (p.injective h)⟩
  invFun q := ⟨(p.symm q.1.1, p.symm q.1.2), fun h => q.2 (p.symm.injective h)⟩
  left_inv q := by apply Subtype.ext; simp
  right_inv q := by apply Subtype.ext; simp

end TropicalConsensus

namespace TropicalConsensusChallenge
open TropicalConsensus Finset Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {σ : Type*} [Fintype σ] [Nonempty σ]

/-- Theorem 1: unique greatest normalized optimum in the tropical hull. -/
theorem canonical_selection (v : σ → ι → ℝ) :
    IsGreatest {x | InHull v x ∧ IsFW v x ∧ x ≤ 0} (hullConsensus v) ∧
      peak (hullConsensus v) = 0 := by
  sorry

/-- Theorem 1: unanimity. -/
theorem regular_unanimity (u : ι → ℝ) (hn : peak u = 0) :
    hullConsensus (fun _ : σ => u) = u := by
  sorry

/-- Theorem 1: anonymity. -/
theorem regular_anonymity (v : σ → ι → ℝ) (e : Equiv.Perm σ) :
    hullConsensus (fun s => v (e s)) = hullConsensus v := by
  sorry

/-- Theorem 1: neutrality, for all coordinate permutations. -/
theorem regular_neutrality (v : σ → ι → ℝ) (e : Equiv.Perm ι) :
    hullConsensus (fun s i => v s (e i)) = fun i => hullConsensus v (e i) := by
  sorry

/-- Theorem 1: the coordinate comparison guarantees implying triplet Pareto and co-Pareto. -/
theorem pareto_copareto (v : σ → ι → ℝ) (i j : ι) :
    ((∀ s, v s i < v s j) → hullConsensus v i < hullConsensus v j) ∧
      ((∀ s, ¬v s i < v s j) → ¬hullConsensus v i < hullConsensus v j) := by
  sorry

/-- Proposition 6: exact projected sublevel sets of the linear program. -/
theorem linear_program_sublevel (v : σ → ι → ℝ) (x : ι → ℝ) (r : ℝ) :
    (∃ hi lo, LPBounds v x hi lo ∧ LPCost hi lo ≤ r) ↔ loss v x ≤ r := by
  sorry

/-- Proposition 6: the second LP selects g uniquely, and projection returns the consensus. -/
theorem two_linear_programs (v : σ → ι → ℝ) {z x : ι → ℝ} (hz : IsFW v z)
    {hi lo : σ → ℝ} (hbound : LPBounds v x hi lo)
    (hcost : LPCost hi lo ≤ loss v z) (hx0 : x ≤ 0)
    (hmax : ∀ (y : ι → ℝ) (hi' lo' : σ → ℝ), LPBounds v y hi' lo' →
      LPCost hi' lo' ≤ loss v z → y ≤ 0 → (∑ i, y i) ≤ ∑ i, x i) :
    x = greatestFW v ∧ hullProject v x = hullConsensus v := by
  sorry

/-- Theorem 1: independent changes of projective representatives do not affect the result. -/
theorem projective_well_defined (v : σ → ι → ℝ) (c : σ → ℝ) :
    hullConsensus (fun s => shift (v s) (c s)) = hullConsensus v := by
  sorry

/-- Proposition 6: both LP stages have an optimal witness, without an attainment assumption. -/
theorem linear_program_attainment (v : σ → ι → ℝ) :
    ∃ (x : ι → ℝ) (hi lo : σ → ℝ), LPBounds v x hi lo ∧ x ≤ 0 ∧
      LPCost hi lo = loss v x ∧
      (∀ (y : ι → ℝ) (hi' lo' : σ → ℝ), LPBounds v y hi' lo' →
        LPCost hi lo ≤ LPCost hi' lo') ∧
      (∀ (y : ι → ℝ) (hi' lo' : σ → ℝ), LPBounds v y hi' lo' →
        LPCost hi' lo' ≤ LPCost hi lo → y ≤ 0 → (∑ i, y i) ≤ ∑ i, x i) ∧
      x = greatestFW v := by
  sorry

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Theorem 1: the unrestricted finite-taxon phylogenetic output. -/
theorem tree_output (v : σ → PairCoord α → ℝ)
    (hv : ∀ s, IsUltrametric (v s)) :
    IsUltrametric (hullConsensus v) ∧ IsFW v (hullConsensus v) := by
  sorry

/-- Theorem 1: actual taxon permutations, via the induced pair-coordinate permutation. -/
theorem taxon_neutrality (v : σ → PairCoord α → ℝ) (p : Equiv.Perm α) :
    hullConsensus (fun s q => v s (pairPerm p q)) =
      fun q => hullConsensus v (pairPerm p q) := by
  sorry

end TropicalConsensusChallenge
