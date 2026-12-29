module

public import TripletStar.WeightedDefs

public section
namespace TripletStar

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem panel_splits (i : Fin 10) (A B : Mask) (hd : disjoint A B = true) :
    budget i A + budget i B + cut i A B ≤ budget i (union A B) := by
  have all : ∀ i : Fin 10, ∀ A B : Mask, disjoint A B = true →
      budget i A + budget i B + cut i A B ≤ budget i (union A B) := by decide +kernel
  exact all i A B hd

theorem panel_budgets :
    budget 1 63 = 20 ∧ budget 2 63 = 20 ∧ budget 4 63 = 20 ∧
    budget 3 63 = 25 ∧ budget 5 63 = 25 ∧ budget 6 63 = 25 ∧ budget 7 63 = 32 := by
  decide +kernel

/-- At a cluster of the center, a split within tolerance
    sends each required proper subcluster into a single child. -/
theorem panel_split_gap (i : Fin 10) (hi : i ∈ blocks)
    (A B : Mask) (hd : disjoint A B = true) (hg : centerPart (union A B))
    (hs : budget i (union A B) ≤ budget i A + budget i B + cut i A B + tolerance i) :
    centerPart A ∧ centerPart B ∧
    ∀ F ∈ internal, subset F (union A B) = true →
      F = union A B ∨ subset F A = true ∨ subset F B = true := by
  have all : ∀ i ∈ blocks, ∀ A B : Mask, disjoint A B = true → centerPart (union A B) →
      budget i (union A B) ≤ budget i A + budget i B + cut i A B + tolerance i →
      centerPart A ∧ centerPart B ∧
      ∀ F ∈ internal, subset F (union A B) = true →
        F = union A B ∨ subset F A = true ∨ subset F B = true := by decide +kernel
  exact all i hi A B hd hg hs

theorem block_facts :
    budget 8 63 = 40 ∧ budget 9 63 = 44 ∧
    (∀ i ∈ blocks, DistinctInputs (selection i) ∧ (∀ t ∈ selection i, Contradicts t) ∧
      profileScore (selection i) center = budget i 63) := by
  unfold DistinctInputs SameTopology Contradicts
  decide +kernel

theorem panel_facts :
    DistinctInputs panel ∧ (∀ t ∈ panel, Contradicts t) ∧
    Valid center ∧ Proper center ∧ leaves center = 63 ∧ Displays center (0, 2, 1) ∧
    Separates 53 (0, 2, 1) ∧
    (panel.map fun t => profileScore [t] center) = [11, 10, 11] ∧
    (panel.map fun t => panel.map fun u => profileScore [u] t) =
      [[20, 5, 5], [5, 20, 5], [5, 5, 20]] := by
  unfold DistinctInputs SameTopology Contradicts
  decide +kernel

theorem profile_facts : DistinctInputs profile ∧ (∀ t ∈ profile, Contradicts t) ∧ Proper witness := by
  unfold DistinctInputs SameTopology Contradicts
  decide +kernel

end TripletStar
