import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Definitions for the partition construction of essential tropical medians. -/
namespace EssentialMedian

variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

/-- The symmetric tropical distance on representatives. It vanishes precisely on constant shifts. -/
noncomputable def tropicalDist (x y : E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun e => x e - y e) -
  Finset.univ.inf' Finset.univ_nonempty (fun e => x e - y e)

/-- Equality in tropical projective space, written without choosing a normalization. -/
def ProjectivelyEqual (x y : E → ℝ) : Prop := ∃ c : ℝ, ∀ e, x e = y e + c

/-- Lower exactly one block of a partition of the coordinate set. -/
def blockSample (u : E → ℝ) (label : E → I) (ε : ℝ) (i : I) (e : E) : ℝ :=
  u e - if label e = i then ε else 0

noncomputable def cost (v : I → E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ i, tropicalDist x (v i)

/-- Ambient tropical Fermat--Weber optimality. -/
def IsMedian (v : I → E → ℝ) (x : E → ℝ) : Prop := ∀ y, cost v x ≤ cost v y

/-- The intended essentiality hypothesis from Lin--Yoshida, Definition 9. -/
def Essential (v : I → E → ℝ) : Prop :=
  ∀ i, ∃ x, (∑ j ∈ Finset.univ.erase i, tropicalDist x (v j)) <
    ∑ j ∈ Finset.univ.erase i, tropicalDist (v i) (v j)

/-- Off-diagonal coordinates of a symmetric taxon dissimilarity.
Oriented pairs only repeat coordinates, which does not change maximum minus minimum. -/
abbrev TaxonPair (α : Type*) := {p : α × α // p.1 ≠ p.2}

/-- The usual positive ultrametric inequalities on off-diagonal distances. -/
def IsUltrametric {α : Type*} (u : TaxonPair α → ℝ) : Prop :=
  (∀ a b (h : a ≠ b), 0 < u ⟨(a,b), h⟩) ∧
  (∀ a b (h : a ≠ b), u ⟨(a,b), h⟩ = u ⟨(b,a), Ne.symm h⟩) ∧
  ∀ a b c (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    u ⟨(a,b), hab⟩ ≤ max (u ⟨(a,c), hac⟩) (u ⟨(b,c), hbc⟩)

/-- Equality of the distance preorder; this preserves every cluster and ranked tree topology. -/
def SameDistanceOrder (x y : E → ℝ) : Prop :=
  ∀ e f, x e ≤ x f ↔ y e ≤ y f

end EssentialMedian
