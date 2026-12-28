module

public import CubeHMM.BeamDefs
public import CubeHMM.Algebra

@[expose] public section

namespace CubeHMM

variable {I A : Type*} [DecidableEq I]

theorem paired_label_translation (E : Cube I → A) (order : List I) (x y : Cube I)
    (h : refinesAlong E order x y) (z : Cube I) (hs : ∀ j, z j = true → j ∈ order) :
    E (xorCube x z) = E (xorCube y z) := by
  induction order generalizing x y z with
  | nil =>
    have hz : z = zeroCube := by
      funext j
      cases he : z j with
      | false => rfl
      | true => exact False.elim (List.not_mem_nil (hs j he))
    rw [hz, xor_zero, xor_zero]
    exact h
  | cons i r ih =>
    rw [refinesAlong] at h
    cases e : z i with
    | false =>
      apply ih x y h.1
      intro j hj
      rcases List.mem_cons.mp (hs j hj) with he | hr
      · subst j
        simp [e] at hj
      · exact hr
    | true =>
      have hsf : ∀ j, flip i z j = true → j ∈ r := by
        intro j hj
        by_cases he : j = i
        · subst j
          simp [flip, xorCube, bit, e] at hj
        · have hj' : z j = true := by simpa [flip, xorCube, bit, he] using hj
          exact (List.mem_cons.mp (hs j hj')).resolve_left he
      have hc (v : Cube I) : xorCube (flip i v) (flip i z) = xorCube v z := by
        unfold flip
        rw [xor_assoc, xor_comm z (bit i), xor_cancel]
      simpa only [hc] using ih _ _ h.2 (flip i z) hsf

theorem profile_by_pairing (E : Cube I → A) (order : List I) (all : ∀ i, i ∈ order)
    (x y : Cube I) : refinesAlong E order x y ↔ Profile E x = Profile E y := by
  constructor
  · intro h
    exact funext (fun z => paired_label_translation E order x y h z (fun j _ => all j))
  · clear all
    induction order generalizing x y with
    | nil => exact profile_refines E
    | cons i r ih =>
      intro h
      exact ⟨ih x y h, ih _ _ (profile_compatible E i x y h)⟩

end CubeHMM
