module

public import CoopSplitRefinement.Metrics
public import CoopSplitRefinement.Support
public import CoopSplitRefinement.Plane

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

namespace Witness

def order : Fin witness.length → List (Fin 6) :=
  ![[2,1], [0], [4,3], [0], [1,3], [5], [2], [5], [4], [4,1], [2]]

def pt (v : ℕ) : Point :=
  match v with
  | 1 => (0, 13/5)
  | 2 => (-8/5, 13/5)
  | 3 => (-11/5, 9/5)
  | 4 => (-12/5, 1/5)
  | 5 => (-9/5, -3/5)
  | 6 => (-4/5, -3/5)
  | 7 => (-3/5, 9/5)
  | 8 => (-7/5, 1/5)
  | 9 => (-3/5, 4/5)
  | 23 => (-4/5, 10/5)
  | 37 => (-11/5, 4/5)
  | 72 => (-7/5, 6/5)
  | _ => (0,0)

def unit : Fin 6 → Point :=
  ![(3/5,4/5), (0,1), (-3/5,4/5), (-4/5,3/5), (-4/5,-3/5), (-1,0)]

def drawn : Graph 6 :=
  [⟨0,9,{2}⟩, ⟨9,7,{1}⟩, ⟨7,1,{0}⟩, ⟨1,23,{4}⟩, ⟨23,2,{3}⟩, ⟨2,3,{0}⟩,
   ⟨3,37,{1}⟩, ⟨37,8,{3}⟩, ⟨8,4,{5}⟩, ⟨4,5,{2}⟩, ⟨5,6,{5}⟩, ⟨6,0,{4}⟩,
   ⟨7,72,{4}⟩, ⟨72,8,{1}⟩, ⟨8,6,{2}⟩]

lemma valid : ValidOrders witness order := by unfold ValidOrders; decide +kernel

lemma refined_drawn : refined witness 9 order = drawn := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma plane : hasPlaneDrawing drawn pt := by
  apply Plane.plain.plane
  decide +kernel

lemma straight : parallelDirections drawn pt unit := by
  apply Plane.straight.parallel
  decide +kernel

lemma length_one : ∀ t, (unit t).1^2 + (unit t).2^2 = 1 := by decide +kernel

end Witness

/-- `lem:goodcut` The prescribed split cuts hold for all subdivision orders on the second example. -/
theorem Proof.witness_cut (orders : Fin witness.length → List (Fin 6))
    (ho : ValidOrders witness orders) :
    let H := refined witness 9 orders
    (∀ s (i j : Fin 7), Reach (without H s) i.val j.val ↔ originalSide s i = originalSide s j) ∧
    (∀ s v, v ∈ vertices H → ∃ i : Fin 7, Reach (without H s) v i.val) := by
  let w : Fin 6 → ℝ≥0 := fun _ => 1
  have hw : ∀ s, 0 < w s := fun _ => one_pos
  obtain ⟨hb,hd,he,_⟩ := Proof.witness_distances w hw
  have hi (i : Fin 7) : i.val ∈ range 7 := mem_range.mpr i.isLt
  have minimal := Proof.essential_minimal witness coreBits hb (range 7) w (by
    intro e h
    obtain ⟨i,j,hij⟩ := he e h
    rw [Witness.target_eq] at hij
    exact ⟨i.val, hi i, j.val, hi j, hij⟩)
  have cuts := Proof.minimal_cuts witness coreBits hb (range 7) w hw (by
    intro i hi j hj
    have d := hd ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩
    rw [Witness.target_eq] at d
    exact d.1) minimal 9 Witness.ids (by simp; omega) orders ho
  constructor
  · intro s i j
    rw [(cuts s).1 _ (hi i) _ (hi j), gap_iff, Witness.side, Witness.side, not_not]
  · intro s v hv
    obtain ⟨i,h,r⟩ := (cuts s).2 v hv
    exact ⟨⟨i,mem_range.mp h⟩,r⟩

/-- `thm:drawing` The second example has a planar unit drawing with its split cuts. -/
theorem Proof.witness_cut_and_drawing :
    ∃ (orders : Fin witness.length → List (Fin 6)) (pos : ℕ → Point) (u : Fin 6 → Point),
      ValidOrders witness orders ∧
      let H := refined witness 9 orders
      hasPlaneDrawing H pos ∧ parallelDirections H pos u ∧
      (∀ s, (u s).1 ^ 2 + (u s).2 ^ 2 = 1) ∧
      (∀ s (i j : Fin 7), Reach (without H s) i.val j.val ↔ originalSide s i = originalSide s j) ∧
      (∀ s v, v ∈ vertices H → ∃ i : Fin 7, Reach (without H s) v i.val) := by
  refine ⟨Witness.order, Witness.pt, Witness.unit, Witness.valid, ?_⟩
  exact ⟨Witness.refined_drawn.symm ▸ Witness.plane, Witness.refined_drawn.symm ▸ Witness.straight,
    Witness.length_one, Proof.witness_cut _ Witness.valid⟩

end

end CoopSplitRefinement
