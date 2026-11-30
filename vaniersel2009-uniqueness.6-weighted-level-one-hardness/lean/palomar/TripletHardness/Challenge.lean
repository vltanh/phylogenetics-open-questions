import Mathlib

/-! Standalone Palomar targets. Proof placeholders are intentional here only.
Definitions are copied verbatim; no project module is imported. -/

-- BEGIN SHARED DEFINITIONS
namespace TripletHardness

abbrev Port := Option (Bool × ℕ)

/-- Rooted triplet relation at one gall (including repeated cut branches). -/
def portTriplet (p q r : Port) : Prop :=
  (p = q ∧ p ≠ r) ∨
  (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    match p, q, r with
    | some (s,i), some (t,j), some (u,k) => s = t ∧ (u ≠ s ∨ (k < i ∧ k < j))
    | some (s,_), some (t,_), none => s = t
    | none, some (t,j), some (u,k) => t ≠ u ∨ k < j
    | some (s,i), none, some (u,k) => s ≠ u ∨ k < i
    | _, _, _ => False)

/-- Compatibility when the three leaves have not necessarily separated yet. -/
def portCompatible (p q r : Port) : Prop :=
  (p = q ∧ p = r) ∨ portTriplet p q r

structure GallCode (ι : Type) where
  height : ℕ
  address : ι → Fin height → Port

/-- Equality of the parts of two addresses strictly before d. -/
def Before {ι : Type} (N : GallCode ι) (d : Fin N.height) (x y : ι) : Prop :=
  ∀ e : Fin N.height, e < d → N.address x e = N.address y e

/-- Display is determined at the first node where the three addresses separate. -/
def Displays {ι : Type} (N : GallCode ι) (x y z : ι) : Prop :=
  ∃ d : Fin N.height, Before N d x y ∧ Before N d x z ∧
    portTriplet (N.address x d) (N.address y d) (N.address z d)

inductive Taxon (α : Type)
  | a | b | c | z | var (v : α)
  deriving DecidableEq, Fintype

open Taxon

/-- Four displayed triplets defining the four-leaf gall. -/
def Scaffold {α : Type} (N : GallCode (Taxon α)) : Prop :=
  Displays N a b z ∧ Displays N a z c ∧ Displays N b z a ∧ Displays N c z b

/-- Two triplets force a variable into the open a--b interval. -/
def Good {α : Type} (N : GallCode (Taxon α)) (v : α) : Prop :=
  Displays N (var v) b a ∧ Displays N b z (var v)

noncomputable def bit (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

noncomputable def anchorCount {α : Type} (N : GallCode (Taxon α)) : ℚ :=
  bit (Displays N a b z) + bit (Displays N a z c) +
  bit (Displays N b z a) + bit (Displays N c z b)

noncomputable def guardCount {α : Type} (N : GallCode (Taxon α)) (v : α) : ℚ :=
  bit (Displays N (var v) b a) + bit (Displays N b z (var v))

abbrev Weights (n : ℕ) := Fin n → Fin n → ℚ

def Nonnegative {n : ℕ} (W : Weights n) : Prop := ∀ u v, 0 ≤ W u v

def Loopless {n : ℕ} (W : Weights n) : Prop := ∀ u, W u u = 0

noncomputable def total {n : ℕ} (W : Weights n) : ℚ := ∑ u, ∑ v, W u v

noncomputable def orderScore {n : ℕ} (W : Weights n) (r : Fin n → ℕ) : ℚ :=
  ∑ u, ∑ v, W u v * bit (r u < r v)

/-- This is the actual weighted triplet objective, written edge by edge.
Each source edge gives its two endpoint guards and its data triplet.
After aggregation, each guard of v has weight equal to v's weighted degree. -/
noncomputable def networkScore {n : ℕ} (W : Weights n)
    (N : GallCode (Taxon (Fin n))) : ℚ :=
  total W * anchorCount N +
  ∑ u, ∑ v, W u v * (guardCount N u + guardCount N v +
    bit (Displays N z (var v) (var u)))

abbrev OrderMask (n : ℕ) := Fin n → Fin n → Bool

noncomputable def rankMask {n : ℕ} (r : Fin n → ℕ) : OrderMask n :=
  fun u v => decide (r u < r v)

noncomputable def orderMasks (n : ℕ) : Finset (OrderMask n) := by
  classical
  exact Finset.univ.filter (fun P => ∃ r : Fin n → ℕ, P = rankMask r)

noncomputable def maskScore {n : ℕ} (W : Weights n) (P : OrderMask n) : ℚ :=
  ∑ u, ∑ v, W u v * bit (P u v = true)

lemma orderMasks_nonempty (n : ℕ) : (orderMasks n).Nonempty := by
  classical
  refine ⟨rankMask (fun _ : Fin n => 0), ?_⟩
  simp only [orderMasks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => 0, rfl⟩

/-- Finite maximum over the comparison patterns realizable by natural ranks. -/
noncomputable def orderOpt {n : ℕ} (W : Weights n) : ℚ :=
  (orderMasks n).sup' (orderMasks_nonempty n) (maskScore W)

/-- A rank realization using one gall; tied ranks lie in the same cut subtree. -/
noncomputable def canonical {n : ℕ} (r : Fin n → ℕ) : GallCode (Taxon (Fin n)) where
  height := 2
  address x d :=
    if d.val = 0 then
      match x with
      | a => some (false, 0)
      | b => some (false, Finset.univ.sup r + 2)
      | c => some (true, 0)
      | z => none
      | var v => some (false, r v + 1)
    else
      match x with
      | var v => some (false, v.val + 1)
      | _ => some (false, 0)

end TripletHardness
-- END SHARED DEFINITIONS

namespace TripletHardnessChallenge
open TripletHardness TripletHardness.Taxon

theorem four_scaffold_completion {A B C Z : Port}
    (h2 : portCompatible A B Z) (h4 : portCompatible A Z C)
    (h3 : portCompatible B Z A) (h7 : portCompatible C Z B) :
    portCompatible A B C ∧ portCompatible C Z A ∧ portCompatible B Z C := by
  sorry

theorem two_guard_interval (s : Bool) (i j : ℕ) (hij : i < j) (V : Port) :
    (portTriplet V (some (s,j)) (some (s,i)) ∧
      portTriplet (some (s,j)) none V) ↔
    ∃ k : ℕ, V = some (s,k) ∧ i < k ∧ k < j := by
  sorry

theorem scaffold_gall {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ d : Fin N.height, ∃ s t : Bool, ∃ i j k : ℕ,
      Before N d a b ∧ Before N d a c ∧ Before N d a z ∧ s ≠ t ∧ i < j ∧
      N.address a d = some (s,i) ∧ N.address b d = some (s,j) ∧
      N.address c d = some (t,k) ∧ N.address z d = none := by
  sorry

theorem guarded_data_order {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ r : α → ℕ, ∀ u v : α, Good N u → Good N v →
      Displays N z (var v) (var u) → r u < r v := by
  sorry

theorem repair_injective {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (N : GallCode (Taxon (Fin n))) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      networkScore W N ≤ 8 * total W + orderScore W r := by
  sorry

theorem canonical_score {n : ℕ} (W : Weights n) (r : Fin n → ℕ) :
    networkScore W (canonical r) = 8 * total W + orderScore W r := by
  sorry

theorem canonical_injective {n : ℕ} (r : Fin n → ℕ) :
    Function.Injective (canonical r).address := by
  sorry

theorem orderOpt_attained_injective {n : ℕ} {W : Weights n} (hW : Nonnegative W) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ orderScore W r = orderOpt W := by
  sorry

theorem exact_optimum {n : ℕ} {W : Weights n} (hW : Nonnegative W) :
    IsGreatest {q : ℚ | ∃ N : GallCode (Taxon (Fin n)), networkScore W N = q}
      (8 * total W + orderOpt W) := by
  sorry

theorem reduction_bounds {n : ℕ} {W : Weights n} (hW : Nonnegative W) (hdiag : Loopless W)
    (N : GallCode (Taxon (Fin n))) :
    8 * total W + orderOpt W ≤ 17 * orderOpt W ∧
    ∃ r : Fin n → ℕ, orderOpt W - orderScore W r ≤
      (8 * total W + orderOpt W) - networkScore W N := by
  sorry

theorem reduction_family_approximation {n : ℕ} {W : Weights n}
    (hW : Nonnegative W) (hdiag : Loopless W) :
    ∃ r : Fin n → ℕ, (17 / 18 : ℚ) * (8 * total W + orderOpt W) ≤
      networkScore W (canonical r) := by
  sorry

theorem approximation_transfer {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (hdiag : Loopless W) (N : GallCode (Taxon (Fin n))) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * total W + orderOpt W) ≤ networkScore W N) :
    ∃ r : Fin n → ℕ, (1 - 17 * ε) * orderOpt W ≤ orderScore W r := by
  sorry

end TripletHardnessChallenge
