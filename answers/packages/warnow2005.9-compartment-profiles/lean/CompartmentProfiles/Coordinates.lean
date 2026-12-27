module
public import CompartmentProfiles.Boxes

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

/-- `relax` Minimizing a single site over all topologies gives one exact set-valued terminal. -/
theorem unit_coordinate {A T : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype T] [Nonempty T] (cost : T → A → ℕ) (p : A) :
    let m := fun r => finiteMinimum fun t => cost t r
    finiteMinimum (fun t => finiteMinimum fun r => cost t r + unitChange p r) =
      finiteMinimum m + (if p ∈ rootSet m then 0 else 1) := by
  intro m
  rw [← unit_root_set_exact]
  apply le_antisymm
  · refine le_min_at _ fun r => ?_
    obtain ⟨t,ht⟩ := min_at (fun t => cost t r)
    change m r = cost t r at ht
    rw [ht]
    exact (min_le_at _ t).trans (min_le_at _ r)
  · refine le_min_at _ fun t => le_min_at _ fun r => ?_
    exact (min_le_at _ r).trans (Nat.add_le_add_right (min_le_at _ t) _)

/-- `boxes` With equal internal costs, covering the coordinate product is necessary and sufficient. -/
theorem common_offset_terminal {A J T : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype J] [Fintype T] [Nonempty T] (c : ℕ) (S : T → J → Finset A) (h : ∀ t j, (S t j).Nonempty) :
    let B := fun j => univ.biUnion (fun t => S t j)
    (∀ x, unitEnvelope (fun _ => c) S x = unitProfile c B x) ↔
      (∀ x : J → A, (∀ j, x j ∈ B j) → ∃ t, ∀ j, x j ∈ S t j) := by
  intro B
  have hm : minimumOffset (fun _ : T => c) = c := by
    obtain ⟨_,hh⟩ := min_at (fun _ : T => c)
    exact hh
  have hs (t : T) (j : J) : S t j ⊆ B j := fun _ hp => mem_biUnion.mpr ⟨t,mem_univ _,hp⟩
  constructor
  · intro he x hx
    have hh := (unit_floor (fun _ => c) S x).mp
      ((he x).trans (((profile_zero ..).mpr hx).trans hm.symm))
    exact ⟨hh.choose,hh.choose_spec.2⟩
  · intro hcover x
    obtain ⟨t₀⟩ := ‹Nonempty T›
    choose fill hf using h t₀
    let y := fun j => if x j ∈ B j then x j else fill j
    have hy (j) : y j ∈ B j := by
      unfold y
      split
      · assumption
      exact hs _ _ (hf j)
    obtain ⟨t,ht⟩ := hcover y hy
    apply le_antisymm
    · refine (min_le_at _ t).trans_eq ?_
      unfold unitProfile
      refine congrArg _ (sum_congr rfl fun j _ => ?_)
      by_cases hb : x j ∈ B j
      · have hx : x j ∈ S t j := by simpa [y,hb] using ht j
        simp [hx,hb]
      · simp [hb,mt (@hs t j (x j)) hb]
    · refine le_min_at _ fun t => Nat.add_le_add_left (sum_le_sum fun j _ => ?_) _
      by_cases ht : x j ∈ S t j
      · simp [ht,hs t j ht]
      simp [ht]
      split <;> omega

end CompartmentProfilesProof
