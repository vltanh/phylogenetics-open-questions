module

public import GhostTransfer.Common
public import GhostTransfer.Input

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V]
variable (I : Input V S)

theorem edge_height {u v : V} (h : VEdge I u v) : I.height v < I.height u := by
  rw [← h.2.1]
  exact I.child_height v h.1

theorem edge_depth {u v : V} (h : VEdge I u v) : I.depth u < I.depth v := by
  rw [← h.2.1]
  exact I.parent_depth v h.1

theorem edge_parent {u v : V} (h : VEdge I u v) : I.event u ≠ .leaf := by
  rw [← h.2.1]
  exact parent_internal I h.1

theorem vertical_some (u : V) (h : I.event u ≠ .leaf) : ∃ v, VEdge I u v := I.vertical_child u h

private def forkStep (u : V) (rec : ∀ v, I.height v < I.height u → V ⊕ S) : V ⊕ S :=
  if h : I.event u = .leaf then .inr (I.species u)
  else
    let v := Classical.choose (vertical_some I u h)
    let x := rec v (edge_height I (Classical.choose_spec (vertical_some I u h)))
    if ∀ w, ∀ hw : VEdge I u w, rec w (edge_height I hw) = x then x else .inl u

private def codes : V → V ⊕ S :=
  (measure I.height).wf.fix (C := fun _ => V ⊕ S) (forkStep I)

private theorem codes_eq (v : V) :
    codes I v = forkStep I v (fun w _ => codes I w) :=
  WellFounded.fix_eq (measure I.height).wf (forkStep I) v

private theorem codes_law (u : V) (hu : I.event u ≠ .leaf) :
    (Retain I (codes I) u ∧ codes I u = .inl u) ∨
      (¬ Retain I (codes I) u ∧ ∀ v, VEdge I u v → codes I u = codes I v) := by
  have e := codes_eq I u
  simp only [forkStep, dite_eq_right hu] at e
  let v := Classical.choose (vertical_some I u hu)
  have hv : VEdge I u v := Classical.choose_spec (vertical_some I u hu)
  split at e
  · rename_i h
    right
    have he : codes I u = codes I v := e
    constructor
    · rintro ⟨w,z,hw,hz,hne⟩
      exact hne ((h w hw).trans (h z hz).symm)
    · exact fun w hw => he.trans (h w hw).symm
  · rename_i h
    left
    have he : codes I u = .inl u := e
    refine ⟨?_,he⟩
    by_contra hf
    exact h fun w hw => by
      by_contra ne
      exact hf ⟨w,v,hw,hv,ne⟩

private def backStep (v : V) (rec : ∀ u, I.depth u < I.depth v → Option V) : Option V :=
  if h : Top I v then none else
  if Retain I (codes I) (I.parent v) then some (I.parent v)
  else rec (I.parent v) (I.parent_depth v (fun e => h (Or.inl e)))

private def backs : V → Option V :=
  (measure I.depth).wf.fix (C := fun _ => Option V) (backStep I)

private theorem backs_eq (v : V) :
    backs I v = backStep I v (fun u _ => backs I u) :=
  WellFounded.fix_eq (measure I.depth).wf (backStep I) v

/-- `lem:plan` The upward and downward passes define the front and back of every vertex. -/
theorem core_exists : Nonempty (Core I) := by
  refine ⟨⟨codes I, backs I, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v h
    rw [codes_eq]
    simp [forkStep,h]
  · intro u h
    obtain ⟨v, _, hv, _⟩ := (show Retain I (codes I) u from h)
    exact ((codes_law I u (edge_parent I hv)).resolve_right fun hn => hn.1 h).2
  · intro u v h e
    exact ((codes_law I u (edge_parent I e)).resolve_left fun ht => h ht.1).2 v e
  · intro v h
    rw [backs_eq]
    simp [backStep,h]
  · intro u v e
    have ht : ¬ Top I v := by simp [Top,e.1,e.2.2]
    rw [backs_eq]
    simp [backStep,ht,e.2.1]

end
end GhostTransfer
