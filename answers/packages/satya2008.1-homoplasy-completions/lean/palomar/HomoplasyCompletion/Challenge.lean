import Mathlib

namespace HomoplasyCompletion

open Finset
open scoped BigOperators

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Phase (n m copies : ℕ) := Fin n → Fin copies → Word m
abbrev Data (n m : ℕ) := Fin n → Fin m → Option ℕ
abbrev Sites (m : ℕ) := Finset (Fin m)
abbrev Gamete := Bool × Bool
abbrev Mask := Finset Gamete

def Dose {n m copies : ℕ} (h : Phase n m copies) (r : Fin n) (i : Fin m) : ℕ :=
  ∑ c : Fin copies, if h r c i then 1 else 0

def FitsOn {n m copies : ℕ} (data : Data n m) (h : Phase n m copies)
    (cols : Sites m) : Prop :=
  ∀ r i d, i ∈ cols → data r i = some d → Dose h r i = d

def EqualOn {n m copies : ℕ} (cols : Sites m) (a b : Phase n m copies) : Prop :=
  ∀ r c i, i ∈ cols → a r c i = b r c i

def GametesInRow {n m copies : ℕ} (h : Phase n m copies)
    (r : Fin n) (i j : Fin m) : Mask :=
  univ.image fun c : Fin copies => (h r c i, h r c j)

def PairConflict {n m copies : ℕ} (h : Phase n m copies) (i j : Fin m) : Prop :=
  (univ : Finset (Fin n)).biUnion (fun r => GametesInRow h r i j) = univ

def Potential {n m copies : ℕ} (data : Data n m) (i j : Fin m) : Prop :=
  ∃ h : Phase n m copies, FitsOn data h univ ∧ PairConflict h i j

def reachable : List (Finset Mask) → Finset Mask
  | [] => {∅}
  | options :: tail => (options.product (reachable tail)).image fun ab => ab.1 ∪ ab.2

def HammingOn {m : ℕ} (cols : Sites m) (a b : Word m) : ℕ :=
  (cols.filter fun i => a i ≠ b i).card

def IsPartition {m : ℕ} (groups : Finset (Sites m)) : Prop :=
  groups.biUnion id = univ ∧
    ∀ a ∈ groups, ∀ b ∈ groups, a ≠ b → Disjoint a b

def CubeConnected {m : ℕ} (vertices : Finset (Word m)) : Prop :=
  vertices.Nonempty ∧ ∀ a ∈ vertices, ∀ b ∈ vertices,
    Relation.ReflTransGen
      (fun x y => x ∈ vertices ∧ y ∈ vertices ∧ HammingOn univ x y = 1) a b

def Explains {n m copies : ℕ} (data : Data n m)
    (vertices : Finset (Word m)) : Prop :=
  ∃ h : Phase n m copies, FitsOn data h univ ∧ ∀ r c, h r c ∈ vertices

def VariesAtEverySite {m : ℕ} (vertices : Finset (Word m)) : Prop :=
  ∀ i, (∃ a ∈ vertices, a i = false) ∧ ∃ b ∈ vertices, b i = true

noncomputable def ConstantSites {n m copies : ℕ} (h : Phase n m copies) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => ∀ r c s d, h r c i = h s d i

end HomoplasyCompletion

namespace HomoplasyCompletion

open Finset
open scoped BigOperators

theorem reachable_append (family : Finset Mask) (rest : List (Finset Mask)) (target : Mask) :
    target ∈ reachable (family :: rest) ↔
      ∃ a ∈ family, ∃ b ∈ reachable rest, a ∪ b = target := by
  sorry

theorem four_witness_rows {n m copies : ℕ} (h : Phase n m copies)
    (i j : Fin m) (hconflict : PairConflict h i j) :
    ∃ witness : Finset (Fin n), witness.card ≤ 4 ∧
      witness.biUnion (fun r => GametesInRow h r i j) = univ := by
  sorry

theorem actual_is_potential {n m copies : ℕ} (data : Data n m)
    (h : Phase n m copies) (i j : Fin m)
    (hfits : FitsOn data h univ) (hconflict : PairConflict h i j) :
    Potential (copies := copies) data i j := by
  sorry

theorem glue_phases {n m copies : ℕ} (data : Data n m)
    (groups : Finset (Sites m)) (hpartition : IsPartition groups)
    (localPhase : Sites m → Phase n m copies)
    (hlocal : ∀ block ∈ groups, FitsOn data (localPhase block) block) :
    ∃ h : Phase n m copies, FitsOn data h univ ∧
      ∀ block ∈ groups, EqualOn block h (localPhase block) := by
  sorry

theorem hamming_additive {m : ℕ} (groups : Finset (Sites m))
    (hpartition : IsPartition groups) (a b : Word m) :
    HammingOn univ a b = ∑ block ∈ groups, HammingOn block a b := by
  sorry

/-- Theorem 1 assumes the complete-data Buneman decomposition.
Both ordinary parsimony and the additive constant-site penalty fit this interface. -/
theorem optimal_completion_from_blocks {n m copies : ℕ} (data : Data n m)
    (groups : Finset (Sites m)) (hpartition : IsPartition groups)
    (globalCost : Phase n m copies → ℕ)
    (blockCost : Sites m → Phase n m copies → ℕ)
    (hdecompose : ∀ h : Phase n m copies, FitsOn data h univ →
      globalCost h = ∑ block ∈ groups, blockCost block h)
    (hlocality : ∀ block ∈ groups, ∀ h k, EqualOn block h k →
      blockCost block h = blockCost block k)
    (localPhase : Sites m → Phase n m copies)
    (hlocal : ∀ block ∈ groups, FitsOn data (localPhase block) block)
    (hoptimal : ∀ block ∈ groups, ∀ h, FitsOn data h block →
      blockCost block (localPhase block) ≤ blockCost block h) :
    ∃ h : Phase n m copies, FitsOn data h univ ∧
      globalCost h = (∑ block ∈ groups, blockCost block (localPhase block)) ∧
      ∀ k : Phase n m copies, FitsOn data k univ → globalCost h ≤ globalCost k := by
  sorry

theorem projected_terminals {n m copies : ℕ} {data : Data n m}
    {vertices : Finset (Word m)} (hexplains : Explains (copies := copies) data vertices)
    (cols : Sites m) :
    ∃ h : Phase n m copies, FitsOn data h cols ∧
      ∀ r c, h r c ∈ vertices := by
  sorry

end HomoplasyCompletion
