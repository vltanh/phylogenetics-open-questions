module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry

variable {V : Type*}

def treeCount (n r : ℕ) := n + r - 1

def arcCount (n r : ℕ) := 2 * n + 3 * r - 1

noncomputable def weightSum [Fintype V] (autOrder : V → ℕ) : ℚ :=
  ∑ v, (1 : ℚ) / (autOrder v : ℚ)

noncomputable def markedWeightSum [Fintype V] (autOrder marks : V → ℕ) : ℚ :=
  ∑ v, (marks v : ℚ) / (autOrder v : ℚ)

noncomputable def arcMultiplicities (m c : ℕ) : Finset (Fin m → Fin (c + 1)) := by
  classical
  exact Finset.univ.filter fun h => (∑ i, (h i).val) = c

open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

inductive Kind (n : ℕ)
  | root
  | leaf (i : Fin n)
  | tree
  | ret
  deriving DecidableEq, Fintype

def Kind.inn : Kind n → ℕ
  | .root => 0
  | .ret => 2
  | _ => 1

def Kind.out : Kind n → ℕ
  | .leaf _ => 0
  | .tree => 2
  | _ => 1

/-- Binary networks allowing parallel arcs. The multiplicity matrix counts directed arcs.
The stem and fixed labels each have a unique vertex. -/
structure Net (n : ℕ) where
  V : Type
  [fin : Fintype V]
  K : V → Kind n
  w : V → V → ℕ
  row (x : V) : ∑ y, w x y = (K x).out
  col (x : V) : ∑ y, w y x = (K x).inn
  stem : ∃! x, K x = .root
  leaves (i : Fin n) : ∃! x, K x = .leaf i
  acyclic : ∃ h : V → ℕ, ∀ x y, 0 < w x y → h x < h y

attribute [instance] Net.fin

namespace Net

variable (G : Net n)

def rank : ℕ := #{x | G.K x = .ret}
def arcs : ℕ := ∑ x, ∑ y, G.w x y

def Simple : Prop := ∀ x y, G.w x y ≤ 1

@[ext]
structure Iso {n : ℕ} (G H : Net n) where
  f : G.V ≃ H.V
  kind (x : G.V) : H.K (f x) = G.K x
  arc (x y : G.V) : H.w (f x) (f y) = G.w x y

variable {G} {H J : Net n}

def Iso.refl (G : Net n) : G.Iso G := ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

def Iso.symm (e : G.Iso H) : H.Iso G where
  f := e.f.symm
  kind x := by simpa using (e.kind (e.f.symm x)).symm
  arc x y := by simpa using (e.arc (e.f.symm x) (e.f.symm y)).symm

def Iso.trans (e : G.Iso H) (d : H.Iso J) : G.Iso J where
  f := e.f.trans d.f
  kind x := (d.kind (e.f x)).trans (e.kind x)
  arc x y := (d.arc (e.f x) (e.f y)).trans (e.arc x y)

def Symmetric (G : Net n) : Prop := ∃ e : G.Iso G, ∃ x, e.f x ≠ x
def order (G : Net n) := Nat.card (G.Iso G)

def mass (G : Net n) : ℝ := if G.Simple then 1 / G.order else 0

end Net

variable {r : ℕ}

def sameNet (n r : ℕ) : Setoid {G : Net n // G.rank = r} where
  r A B := Nonempty (A.val.Iso B.val)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

/-- Isomorphism classes at a fixed leaf count and rank. -/
def Tier (n r : ℕ) := Quotient (sameNet n r)

namespace Tier

def rep (x : Tier n r) := (Quotient.out (s := sameNet n r) x).val

end Tier

/-- The auxiliary model allows parallel arcs. Symmetry acts on vertices. -/
def total (n r : ℕ) := Nat.card (Tier n r)

def moved (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Symmetric}

/-- Counts in the simple model of van Iersel et al., Definition 7. -/
def simple (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Simple}

def symmetric (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Simple ∧ x.rep.Symmetric}

def rigid (n r : ℕ) := Nat.card {x : Tier n r // x.rep.Simple ∧ ¬x.rep.Symmetric}

def weight (n r : ℕ) : ℝ := ∑ᶠ x : Tier n r, x.rep.mass

/-- Uniform symmetry probability. The denominator is positive at rank at least two. -/
def probability (n r : ℕ) : ℝ := (symmetric n r : ℝ) / simple n r

/-- Total variation, summed over the excess of reciprocal mass over uniform mass. -/
def bias (n r : ℕ) : ℝ :=
  ∑ᶠ x : Tier n r, max (x.rep.mass / weight n r -
    (if x.rep.Simple then (1:ℝ) / simple n r else 0)) 0

end
end FixedLeafSymmetry

namespace FixedLeafSymmetry
open Finset Filter Topology

variable {V : Type*} {A B : Type*} {n r : ℕ}

theorem network_model (G : Net n) (r : ℕ) :
    Fintype.card G.V = 2 * (n + G.rank) ∧ G.arcs = arcCount n G.rank ∧ Finite (Tier n r) := by
  sorry

theorem folding :
    ∃ C : ℕ, 0 < C ∧ ∀ n r : ℕ, moved n r ≤ ∑ j ∈ range (r - 1),
      (2 * (n + j)) * C ^ (r - j) * total n j := by
  sorry

theorem parallel_bound (n r : ℕ) :
    2 * total n (r + 1) ≤ 2 * simple n (r + 1) + 2 * moved n (r + 1) +
      (arcCount n r + 1) * total n r + arcCount n r * simple n r := by
  sorry

theorem growth (n r : ℕ) : (arcCount n r : ℝ) * ((arcCount n r : ℝ) - 1) * weight n r ≤
    4 * ((r+1 : ℕ) : ℝ) * weight n (r+1) := by
  sorry

theorem weight_pos (hn : 0 < n) (hr : 2 ≤ r) : 0 < weight n r := by
  sorry

theorem denominator_pos (hn : 0 < n) (hr : 2 ≤ r) : 0 < simple n r := by
  sorry

theorem uniform_moved :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      ((n : ℝ)+r)^3 * moved n r ≤ B * r * (r-1 : ℝ) * weight n r := by
  sorry

theorem uniform_upper :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      ((n : ℝ)+r)^3 * probability n r ≤ B * r * (r-1 : ℝ) := by
  sorry

theorem fixed_leaf_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (fun r => probability n r) atTop (𝓝 0) := by
  sorry

theorem fixed_leaf_conjecture_false (n : ℕ) (hn : 0 < n) :
    ¬ Tendsto (fun r => probability n r) atTop (𝓝 1) := by
  sorry

theorem growing_leaves_limit (r : ℕ → ℕ) :
    Tendsto (fun n => probability n (r n)) atTop (𝓝 0) := by
  sorry

theorem delete_bound (n r : ℕ) :
    (r+1) * rigid n (r+1) ≤ (arcCount n r)^2 * total n r := by
  sorry

theorem crossed_bound (n r : ℕ) :
    treeCount n r * rigid n r ≤ symmetric n (r+2) := by
  sorry

theorem rigid_comparison :
    ∃ D : ℝ, 0 < D ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      (total n r : ℝ) ≤ D * rigid n r := by
  sorry

theorem uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * probability n r := by
  sorry

theorem sharp_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * probability n r ∧
      ((n : ℝ)+r)^3 * probability n r ≤ B * r * (r-1 : ℝ) := by
  sorry

theorem sampling_bias (n r : ℕ) (hw : 0 < weight n r)
    (hp : probability n r ≤ 1/2) :
    bias n r = rigid n r * (1 / weight n r - 1 / (simple n r : ℝ)) ∧
      probability n r / 3 ≤ bias n r ∧ bias n r ≤ probability n r := by
  sorry

theorem bias_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → 2 ≤ r → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * bias n r ∧
      ((n : ℝ)+r)^3 * bias n r ≤ B * r * (r-1 : ℝ) := by
  sorry

theorem multigraph_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → 2 ≤ r → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * ((moved n r : ℝ) / total n r) ∧
      ((n : ℝ)+r)^3 * ((moved n r : ℝ) / total n r) ≤ B * r * (r-1 : ℝ) := by
  sorry

theorem leading_counts (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, 0 < L ∧ ∃ k : ℕ, ∀ r, k ≤ r →
      |Real.log (rigid n r) - (r : ℝ) * Real.log r| ≤ L*r ∧
      |Real.log (symmetric n r) - (r : ℝ) * Real.log r| ≤ L*r := by
  sorry

theorem parent_order_divisibility (G X : Type*) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (r : ℕ) (horders : Fintype.card X = 2 ^ r)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Fintype.card G ∣ 2 ^ r := by
  sorry

theorem order_divides {G : Net n} (h : G.Simple) : G.order ∣ 2 ^ G.rank := by
  sorry

theorem port_pairing_count [Fintype V] (n r : ℕ) (autOrder : V → ℕ)
    (hgroups : ∀ v, 0 < autOrder v ∧ autOrder v ≤ 2 ^ r)
    (hlabelled : weightSum autOrder * (2 : ℚ) ^ (treeCount n r + r) *
      ((treeCount n r).factorial : ℚ) * (r.factorial : ℚ) ≤ (arcCount n r).factorial) :
    Fintype.card V * 2 ^ treeCount n r * (treeCount n r).factorial * r.factorial ≤
      (arcCount n r).factorial := by
  sorry

theorem topology_bound (n r : ℕ) :
    simple n r * 2 ^ treeCount n r * (treeCount n r).factorial * r.factorial ≤
      (arcCount n r).factorial := by
  sorry

theorem permutation_family_count (A : Type*) [Fintype A] (k : ℕ)
    (twoChains : Equiv.Perm (Fin k) → A) (recover : Function.Injective twoChains) :
    k.factorial ≤ Fintype.card A := by
  sorry

theorem gadget_multiplicity_count (m c : ℕ) (hm : 0 < m) :
    (arcMultiplicities m c).card = (m + c - 1).choose c := by
  sorry

theorem gadget_family_count (A B : Type*) [Fintype A] [Fintype B]
    (m c : ℕ) (hm : 0 < m)
    (insert : A × {x // x ∈ arcMultiplicities m c} → B)
    (recover : Function.Injective insert) :
    Fintype.card B ≥ (m + c - 1).choose c * Fintype.card A := by
  sorry

theorem weighted_growth_step [Fintype A] [Fintype B] (n r : ℕ)
    (autA marksA : A → ℕ) (autB marksB : B → ℕ)
    (hposA : ∀ a, 0 < autA a) (hposB : ∀ b, 0 < autB b)
    (hinput : ∀ a, (arcCount n r).choose 2 ≤ marksA a)
    (houtput : ∀ b, marksB b ≤ 2 * (r + 1))
    (hmarks : markedWeightSum autA marksA = markedWeightSum autB marksB) :
    (((arcCount n r).choose 2 : ℕ) : ℚ) * weightSum autA ≤
      2 * ((r + 1 : ℕ) : ℚ) * weightSum autB := by
  sorry

theorem contractible_gadget_weight (Wsmall Wlarge Wmarked : ℚ) (m g : ℕ)
    (hWlarge : 0 < Wlarge) (hg : 0 < g)
    (hmark : (g : ℚ) * Wmarked = (m : ℚ) * Wsmall) :
    Wmarked / Wlarge = (m : ℚ) * Wsmall / ((g : ℚ) * Wlarge) := by
  sorry

end FixedLeafSymmetry
