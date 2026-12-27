module

public import BoundaryTrees.Network
public import BoundaryTrees.Intersection

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}
variable {D : Law} {Q : Signal X}

omit [Fintype X] [DecidableEq X] in
lemma id_trimmed : trimmed (∅ : Finset (Finset X)) (fun _ => identity) :=
  ⟨by simp,fun _ _ => rfl,fun _ => normalized_id⟩

lemma correction_id (U : Signal X) (s : Finset X) : correction one U s = splitSpectrum U s := by
  funext h
  simp [correction,splitSpectrum,restore,index,walsh,one]

/-- `thm:bridge` A healthy target determines all adjustable split channels uniquely. -/
theorem Proof.bridge {X : Type} [Fintype X] [DecidableEq X] (D : Law) (S : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (U Q : Signal X) (u : healthy U) (q : healthy Q) :
    Q ∈ D.slice S U ↔ agrees S U Q ∧ ∀ s ∈ S, D.accepts (correction U Q s) := by
  have desc (a) (ha : D.channels S a) :
      extend U S a = Q ↔ agrees S U Q ∧ ∀ s ∈ S, a s = correction U Q s := by
    simpa only [union_empty,show extend Q ∅ (fun _ => identity) = Q from
      funext fun _ => by simp [extend],show ∀ k, identity k = 1 from fun _ => rfl,
      mul_one,funext_iff] using
      Proof.contrast U Q u q S ∅ a _ (ha.trimmed proper) id_trimmed
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨h,j⟩ := (desc a ha).mp e.symm
    exact ⟨h,fun s hs => j _ hs ▸ (ha s).in hs⟩
  rintro ⟨h,j⟩
  let a (s) := if s ∈ S then correction U Q s else identity
  have e (s) (m : s ∈ S) : a s = correction U Q s := ite_eq_left m
  have ha : D.channels S a := by
    intro s
    by_cases m : s ∈ S
    · simpa [Law.admits,m,a] using j s m
    simp [Law.admits,m,a]
  exact ⟨a,ha,((desc a ha).mpr ⟨h,e⟩).symm⟩

/-- `cor:target` A test for a given tree using split spectra of an arbitrary signal. -/
theorem Proof.target {X : Type} [Fintype X] [DecidableEq X] (D : Law) (anchor : X)
    (t : TreeSplits X anchor) (Q : Signal X) (q : healthy Q) :
    Q ∈ D.slice t.sides one ↔
    (∀ r, r ≠ 0 → outside t.sides r → index Q r = 0) ∧
    ∀ s ∈ t.sides, D.accepts (splitSpectrum Q s) := by
  have z (r : X → Character) : index one r = 0 := by simp [index,walsh,one]
  simpa only [agrees,z,eq_comm (a := (0 : ℝ)),correction_id] using
    Proof.bridge D t.sides t.nonempty one Q healthy_one q

end
end BoundaryTrees
