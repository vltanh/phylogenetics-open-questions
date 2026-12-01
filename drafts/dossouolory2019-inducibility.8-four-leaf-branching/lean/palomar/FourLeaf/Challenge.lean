import Mathlib

/-! Independent mathematical challenge. Its intentional holes are excluded from the proof audit. -/

-- BEGIN SHARED DEFINITIONS
/-! Concrete definitions. No extremal bound or recurrence is an assumption. -/
namespace FourLeaf
open scoped BigOperators

noncomputable def moment {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, x i ^ k

noncomputable def form {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  c * moment x 1 ^ 4 - 6 * moment x 1 ^ 2 * moment x 2 +
  12 * moment x 1 * moment x 3 + 6 * moment x 2 ^ 2 - (12+c)*moment x 4

noncomputable def cross {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (moment x 1 ^ 2 * moment x 2 - 2 * moment x 1 * moment x 3 +
    2 * moment x 4 - moment x 2 ^ 2 - moment x 1 ^ 3 +
    3 * moment x 1 * moment x 2 - 2 * moment x 3) / 4

/-- Ordered child positions are bookkeeping only: all invariants are symmetric. -/
inductive Tree where
  | leaf : Tree
  | node (arity : ℕ) (child : Fin arity → Tree) : Tree

@[simp] def leaves : Tree → ℕ
  | .leaf => 1
  | .node _ child => ∑ i, leaves (child i)

/-- A topological d-ary tree has between two and d children at every internal node. -/
def Valid (d : ℕ) : Tree → Prop
  | .leaf => True
  | .node k child => 2 ≤ k ∧ k ≤ d ∧ ∀ i, Valid d (child i)

/-- Number of unordered pairs chosen from different root branches. -/
noncomputable def branchPairs {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i< j then x i*x j else 0

/-- Explicit (2,1,1) leaf allocation at the root: choose the double branch,
choose two leaves there, and choose one leaf from each of two other branches. -/
noncomputable def rootAlloc {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  ∑ i, ((a i).choose 2 : ℝ) *
    branchPairs (fun j => if j=i then 0 else (a j : ℝ))

/-- Primitive root allocation count for occurrences of the four-leaf target.
The one-branch case recurses; the only other valid allocation is (2,1,1). -/
noncomputable def copies : Tree → ℝ
  | .leaf => 0
  | .node _ child => (∑ i, copies (child i)) + rootAlloc (fun i => leaves (child i))

/-- Quartic potential deficit, additive up to explicit local penalties. -/
noncomputable def deficit (c : ℝ) (T : Tree) : ℝ :=
  c*((leaves T : ℝ)^4-(leaves T : ℝ))-24*copies T

noncomputable def normalized (T : Tree) : ℝ :=
  24 * copies T / (leaves T : ℝ)^4

noncomputable def density (T : Tree) : ℝ :=
  24 * copies T / ((leaves T : ℝ) * ((leaves T : ℝ)-1) *
    ((leaves T : ℝ)-2) * ((leaves T : ℝ)-3))

@[simp] def complete (r : ℕ) : ℕ → Tree
  | 0 => .leaf
  | h+1 => .node r (fun _ => complete r h)

/-- Limits of ordinary leaf-subset densities along growing valid trees. -/
def limitDensitiesOf (P : Tree → Prop) : Set ℝ :=
  {a | ∃ T : ℕ → Tree, (∀ h, P (T h)) ∧
    Filter.Tendsto (fun h => leaves (T h)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun h => density (T h)) Filter.atTop (nhds a)}

def limitDensities (d : ℕ) : Set ℝ := limitDensitiesOf (Valid d)

def allLimitDensities : Set ℝ := limitDensitiesOf (fun T => ∃d, Valid d T)

end FourLeaf
-- END SHARED DEFINITIONS

namespace FourLeafChallenge
open FourLeaf
open Filter
open scoped BigOperators

theorem rootAlloc_eq_cross {n : ℕ} (a : Fin n → ℕ) :
    rootAlloc a = cross (fun i => (a i : ℝ)) := by
  sorry

theorem cubic_nonnegative {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ moment x 1^3-3*moment x 1*moment x 2+2*moment x 3 := by
  sorry

theorem universal_quartic {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ form (18/31) x := by
  sorry

theorem four_quartic {n : ℕ} (hn : n≤4) (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ form (4/7) x := by
  sorry

theorem universal_zero_support {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i)
    (hs : 0<∑i,x i) (hz : form (18/31) x=0) :
    ((Finset.univ.filter (fun i => x i≠0)).card=1 ∨
      (Finset.univ.filter (fun i => x i≠0)).card=5) ∧
    (∀i j,0< x i → 0< x j → x i=x j) := by
  sorry

theorem four_zero_support {n : ℕ} (hn : n≤4) (x : Fin n → ℝ) (hx : ∀i,0≤ x i)
    (hs : 0<∑i,x i) (hz : form (4/7) x=0) :
    ((Finset.univ.filter (fun i => x i≠0)).card=1 ∨
      (Finset.univ.filter (fun i => x i≠0)).card=4) ∧
    (∀i j,0< x i → 0< x j → x i=x j) := by
  sorry

theorem deficit_node (c : ℝ) (n : ℕ) (child : Fin n → Tree) :
    deficit c (.node n child) = (∑i,deficit c (child i)) +
      form c (fun i => (leaves (child i) : ℝ)) +
      6*(moment (fun i => (leaves (child i) : ℝ)) 1^3-
        3*moment (fun i => (leaves (child i) : ℝ)) 1*
          moment (fun i => (leaves (child i) : ℝ)) 2+
        2*moment (fun i => (leaves (child i) : ℝ)) 3) := by
  sorry

theorem finite_universal_bound (d : ℕ) (T : Tree) (hT : Valid d T) :
    24*copies T ≤ (18/31:ℝ)*((leaves T : ℝ)^4-(leaves T : ℝ)) := by
  sorry

theorem finite_four_bound (T : Tree) (hT : Valid 4 T) :
    24*copies T ≤ (4/7:ℝ)*((leaves T : ℝ)^4-(leaves T : ℝ)) := by
  sorry

theorem complete_four_count (h : ℕ) :
    copies (complete 4 h) =
      (5*((4:ℝ)^h)^4-21*((4:ℝ)^h)^3+16*(4:ℝ)^h)/210 := by
  sorry

theorem complete_five_count (h : ℕ) :
    copies (complete 5 h) =
      (6*((5:ℝ)^h)^4-31*((5:ℝ)^h)^3+25*(5:ℝ)^h)/248 := by
  sorry

theorem complete_four_limit : Tendsto (fun h => density (complete 4 h)) atTop (nhds (4/7:ℝ)) := by
  sorry

theorem complete_five_limit : Tendsto (fun h => density (complete 5 h)) atTop (nhds (18/31:ℝ)) := by
  sorry

theorem inducibility_four : IsGreatest (limitDensities 4) (4/7:ℝ) := by
  sorry

theorem inducibility_ge_five (d : ℕ) (hd : 5≤ d) :
    IsGreatest (limitDensities d) (18/31:ℝ) := by
  sorry

theorem unbounded_inducibility : IsGreatest allLimitDensities (18/31:ℝ) := by
  sorry

end FourLeafChallenge
