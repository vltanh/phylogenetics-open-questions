module

public import GhostTransfer.Validity

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Sketch

variable {I} (A : Sketch I)

theorem terminal_path (s : S) : A.host.path (A.terminal s) (.species s) := by
  unfold terminal
  split
  · rename_i h
    exact .single (.inr (.inr ⟨s,h,rfl,rfl⟩))
  · exact .refl

omit [Fintype S] in
theorem leaf_placed {v : V} (h : I.event v = .leaf) :
    A.image v = .inl (.species (I.species v)) := by simp [image,h]

omit [Fintype S] in
theorem spec_placed {v : V} (h : I.event v = .speciation) :
    A.image v = .inl (.branch v) := by simp [image,h]

omit [Fintype S] in
theorem other_placed {v : V} (hl : I.event v ≠ .leaf) (hs : I.event v ≠ .speciation) :
    A.image v = .inr (A.incoming v) := by simp [image,hl,hs]

theorem through (v : V) : A.host.path (start (A.image v)) (finish (A.image v)) := by
  unfold image
  split
  · exact .refl
  split
  · exact .refl
  · exact .single (A.wire_in v)

theorem landing_above (d : Diverse I) (v : V) : A.host.above (.inr (A.incoming v)) (A.image v) := by
  unfold image
  split
  · rename_i hl
    right
    change A.host.path (A.aim v) (.species (I.species v))
    rw [A.aim_leaf hl]
    exact A.terminal_path _
  split
  · rename_i hs
    right
    change A.host.path (A.aim v) (.branch v)
    rw [A.aim_retained (A.diverse_kept d hs)]
    exact .refl
  · exact .inl rfl

theorem aim_down (d : Diverse I) (v : V) : A.host.path (A.aim v) (finish (A.image v)) := by
  rcases A.landing_above d v with eq|p
  · rw [← eq]
    exact .refl
  · exact p.trans (A.through v)

theorem enter_down (d : Diverse I) (v : V) : A.host.path (A.entry v) (start (A.image v)) := by
  rcases A.landing_above d v with eq|p
  · rw [← eq]
    exact .refl
  · exact p.head (A.wire_in v)

omit [Fintype S] in
theorem at_branch {u : V} (r : Retain I A.front u) :
    finish (A.image u) = .branch u := by
  have hl : I.event u ≠ .leaf := by
    obtain ⟨_,_,e,_⟩ := r
    exact edge_parent I e
  by_cases hs : I.event u = .speciation
  · rw [A.spec_placed hs,finish]
  · rw [A.other_placed hl hs,finish]
    exact A.aim_retained r

theorem step_above (d : Diverse I) {u v : V} (e : VEdge I u v) :
    A.host.above (A.image u) (A.image v) := by
  by_cases r : Retain I A.front u
  · right
    rw [A.at_branch r,← A.enter_step r e]
    exact A.enter_down d v
  have ns : I.event u ≠ .speciation := fun hs => r (A.diverse_kept d hs)
  have eq : A.incoming u = A.incoming v := by
    rw [incoming,incoming,A.enter_pass r e,A.aim_eq (A.pass _ _ r e)]
  rw [A.other_placed (edge_parent I e) ns,eq]
  exact A.landing_above d v

theorem above_path (d : Diverse I) {u v : V} (e : VReach I u v) :
    A.host.above (A.image u) (A.image v) := by
  induction e with
  | refl => exact .inl rfl
  | @tail v w hp h ih =>
    have last := A.step_above d h
    rcases ih with eq|p
    · rw [eq]
      exact last
    rcases last with eq|q
    · rw [← eq]
      exact .inr p
    exact .inr (p.trans ((A.through v).trans q))

theorem above_finish {u v : V} (h : A.host.above (A.image u) (A.image v)) :
    A.host.path (finish (A.image u)) (finish (A.image v)) := by
  rcases h with e|p
  · rw [e]
    exact .refl
  · exact p.trans (A.through v)

/-- `lem:pass` Vertical descent allows equal images only on a shared arc. -/
theorem ancestral (d : Diverse I) {u v : V} (h : Relation.TransGen (VEdge I) u v) :
    A.host.above (A.image u) (A.image v) ∧
    (A.image u = A.image v → ∃ e, A.image u = .inr e) := by
  refine ⟨A.above_path d h.to_reflTransGen,?_⟩
  have ht : geneTime I u < geneTime I v := by
    induction h with
    | single e => exact gene_edge_dated I e.1 e.2.1
    | tail _ e ih => exact ih.trans (gene_edge_dated I e.1 e.2.1)
  intro eq
  cases he : A.image u with
  | inl z =>
    have hs := A.synced he
    have hw := A.synced (eq.symm.trans he)
    exact (ne_of_lt ht (hs.trans hw.symm)).elim
  | inr e => exact ⟨e,rfl⟩

theorem distinct_children (d : Diverse I) {u : V} (hu : I.event u = .speciation) :
    ∃ z v w, A.image u = .inl z ∧ VEdge I u v ∧ VEdge I u w ∧
      A.host.separates z (finish (A.image v)) (finish (A.image w)) := by
  have r := A.diverse_kept d hu
  obtain ⟨v,w,ev,ew,hne⟩ := show Retain I A.front u from r
  refine ⟨.branch u,v,w,A.spec_placed hu,ev,ew,A.aim v,A.aim w,?_,?_,
    A.aim_diff hne,A.aim_down d v,A.aim_down d w⟩
  · rw [← A.enter_step r ev]
    exact A.wire_in v
  · rw [← A.enter_step r ew]
    exact A.wire_in w

end Sketch

end
end GhostTransfer
