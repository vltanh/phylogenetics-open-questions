module

public import CoopSplitRefinement.Plane
public import CoopSplitRefinement.Paths

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

open A2

lemma A2.toward.root {rank : ℕ → ℕ} (h : toward G rank) (hx : x ∈ vertices G) :
    Reach G x 0 := by
  generalize hv : rank x = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases z : x = 0
    · subst x; exact .refl _ _
    obtain ⟨e, he, ⟨rfl, lt⟩|⟨rfl,lt⟩⟩ := h x hx z
    · have p : LabelStep G e.tail e.head e.labels := ⟨e, he, rfl, .inl ⟨rfl,rfl⟩⟩
      exact Reach.trans ⟨_,p.path⟩ (ih _ (lt.trans_eq hv) (Plane.endpoints he).2 rfl)
    · have p : LabelStep G e.head e.tail e.labels := ⟨e, he, rfl, .inr ⟨rfl,rfl⟩⟩
      exact Reach.trans ⟨_,p.path⟩ (ih _ (lt.trans_eq hv) (Plane.endpoints he).1 rfl)

namespace Cut

def rank (v : ℕ) : ℕ :=
  ([0,1,2,3,4,5,7,8,9,10,12,13,6,11,1,2][v]?).getD v

set_option maxHeartbeats 5000000 in
lemma plain : Plane.plain network pt := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma corner : rim pt 16 12 network := by decide +kernel

end Cut

set_option maxHeartbeats 3000000 in
/-- `lem:network` The isolated singleton splits give a plane network with the leaves in circular order. -/
theorem Proof.leaf_network : Cut.isolates ∧ coop Cut.network 16 12 := by
  refine ⟨?_, (fun _ => toward.root (rank := Cut.rank) (by decide +kernel)), ?_, ?_, Cut.pt, Cut.plain.plane, Cut.corner⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end

end CoopSplitRefinement
