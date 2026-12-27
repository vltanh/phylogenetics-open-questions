module

public import CoopSplitRefinement.Calls
public import CoopSplitRefinement.Subdivision
public import CoopSplitRefinement.Plane

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

open A2

set_option maxHeartbeats 2500000 in
/-- `lem:pruning` The face test selects the indicated deletions in the interior. -/
theorem Proof.pruning :
    A2.prune Cut.outer Cut.faces Cut.inside Cut.drops ∧
    Cut.core = Cut.outside ++ Cut.inside.filter (· ∉ Cut.drops) ++ Cut.chord ∧
    Cut.network = Cut.core ++ Cut.pendants := by
  decide +kernel

lemma Plan.keep (P : Plan m) {x : ℕ} (h : x ∈ vertices P.graph) :
    x ∈ vertices P.result := by
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
  have step (k : ℕ) (hk : k < P.size j) :
      P.node j k ∈ vertices P.result ∧ P.node j (k+1) ∈ vertices P.result :=
    Plane.endpoints ((P.member _).mpr ⟨j, k, hk, rfl⟩)
  have hp := P.nonempty j
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl
  · have e := (step 0 hp).1
    rwa [P.first] at e
  · have e := (step (P.size j - 1) (by omega)).2
    rwa [Nat.sub_add_cancel hp, P.last] at e

lemma isolated {v t : ℕ} (h : ∀ e ∈ G, e.tail ≠ v ∧ e.head ≠ v)
    (r : Reach G v t) : v = t := by
  obtain ⟨_,p⟩ := r
  cases p with
  | nil => rfl
  | cons e _ =>
    obtain ⟨f,hf,_,⟨h',_⟩|⟨_,h'⟩⟩ := e
    · exact ((h f hf).1 h').elim
    · exact ((h f hf).2 h').elim

namespace Cut

lemma below : coreBelow network 28 := by unfold coreBelow; decide +kernel

lemma orphan : ∀ u ∈ ({14,15} : Finset ℕ), u ∈ vertices network ∧ u < 28 ∧
    ∀ e ∈ without network 2, e.tail ≠ u ∧ e.head ≠ u := by decide +kernel

end Cut

/-- `lem:orphans` The deleted split isolates the internal corners from every other old vertex. -/
theorem Proof.cut_failure (base : ℕ) (hb : 28 ≤ base)
    (orders : Fin Cut.network.length → List (Fin 20))
    (ho : ValidOrders Cut.network orders) :
    let H := refined Cut.network base orders
    (∀ i : Fin 12, 16+i.val ∈ vertices H) ∧
    ∀ v ∈ ({14,15} : Finset ℕ), v ∈ vertices H ∧
      ∀ t : ℕ, t < 28 → Reach (without H 2) v t → v = t := by
  have hb' : coreBelow Cut.network base := by
    intro e he
    obtain ⟨u,v⟩ := Cut.below e he
    exact ⟨u.trans_le hb,v.trans_le hb⟩
  let P := Plan.mk Cut.network base orders hb' ho
  refine ⟨?_,?_⟩
  · have aux : ∀ i : Fin 12, 16+i.val ∈ vertices Cut.network := by decide +kernel
    exact fun i => P.keep (aux i)
  intro v hv
  obtain ⟨hm,lt,hh⟩ := Cut.orphan v hv
  refine ⟨P.keep hm, ?_⟩
  intro t ht h
  exact isolated hh ((Proof.subdivision_cut Cut.network base hb' orders ho 2 v t
    (lt.trans_le hb) (ht.trans_le hb)).mp h)

end

end CoopSplitRefinement
