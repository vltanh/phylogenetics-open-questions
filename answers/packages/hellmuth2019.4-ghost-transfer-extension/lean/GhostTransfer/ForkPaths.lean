module

public import GhostTransfer.ForkCount

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Forks

omit [Fintype S] [DecidableEq S] in
theorem vf (u : V) (h : I.event u ≠ .leaf) :
    finish (image I u) = .gene u := by
  unfold image
  rw [ite_eq_right h]
  split <;> rfl

omit [Fintype S] [DecidableEq S] in
theorem lf (u : V) (h : I.event u = .leaf) :
    image I u = .inl (.tip (I.species u)) := by simp [image,h]

omit [DecidableEq S] in
theorem through (v : V) : (net I).path (start (image I v)) (finish (image I v)) := by
  unfold image
  split
  · exact .refl
  split
  · exact .refl
  · exact .single rfl

omit [DecidableEq S] in
theorem tip_path {v : V} (h : I.event v = .leaf) :
    (net I).path (.gene v) (.tip (I.species v)) := by
  have p : (net I).path (.gene v) (.lower (I.species v)) :=
    .single (.inr ⟨v,rfl,h,rfl⟩)
  exact p.tail rfl

omit [DecidableEq S] in
theorem gene_down (v : V) : (net I).path (.gene v) (finish (image I v)) := by
  by_cases l : I.event v = .leaf
  · rw [lf I v l]
    exact tip_path I l
  · rw [vf I v l]
    exact .refl

omit [DecidableEq S] in
theorem landing_above (v : V) : (net I).above (.inr (arrival I v)) (image I v) := by
  unfold image
  split
  · rename_i hl
    exact .inr (tip_path I hl)
  split
  · exact .inr .refl
  · exact .inl rfl

omit [DecidableEq S] in
theorem step (u v : V) (e : VEdge I u v) :
    (net I).path (finish (image I u)) (start (image I v)) := by
  rw [vf I u (edge_parent I e),← (attach_gene I).mpr e]
  rcases landing_above I v with eq|p
  · rw [← eq]
    exact .refl
  · exact p.head (show (net I).edge (attach I v) (.gene v) from rfl)

omit [DecidableEq S] in
theorem strict_path {u v : V} (e : Relation.TransGen (VEdge I) u v) :
    (net I).path (finish (image I u)) (start (image I v)) := by
  induction e with
  | single he => exact step I _ _ he
  | @tail v w _ h ih =>
    exact ih.trans ((through I v).trans (step I v w h))

omit [DecidableEq S] in
theorem advance {u v : V} (h : VReach I u v) :
    (net I).path (finish (image I u)) (finish (image I v)) := by
  induction h with
  | refl => exact .refl
  | @tail v w _ e ih => exact ih.trans ((step I v w e).trans (through I w))

omit [Fintype S] [DecidableEq S] in
theorem disjoint_images {u v : V} (h : Relation.TransGen (VEdge I) u v) :
    image I u ≠ image I v := by
  have depth : I.depth u < I.depth v := by
    induction h with
    | single e => exact edge_depth I e
    | tail _ e ih => exact ih.trans (edge_depth I e)
  have internal : I.event u ≠ .leaf := by
    clear depth
    induction h with
    | single e => exact edge_parent I e
    | tail _ _ ih => exact ih
  intro e
  have hh := congrArg finish e
  rw [vf I u internal] at hh
  by_cases l : I.event v = .leaf
  · rw [lf I v l,finish] at hh
    contradiction
  · rw [vf I v l] at hh
    exact (ne_of_lt depth) (congrArg I.depth (Socket.gene.inj hh))

omit [DecidableEq S] in
theorem separation {u : V} (h : I.event u = .speciation) :
    ∃ z v w, image I u = .inl z ∧ VEdge I u v ∧ VEdge I u w ∧
      (net I).separates z (finish (image I v)) (finish (image I w)) := by
  obtain ⟨v,w,hv,hw,ne⟩ := vertical_children I (u := u) (by simp [h]) (by simp [h])
  exact ⟨.gene u,v,w,by simp [image,h],hv,hw,.gene v,.gene w,vertical_link I hv,
    vertical_link I hw,fun he => ne (Socket.gene.inj he),gene_down I v,gene_down I w⟩

def info : Socket V S → S → Prop
  | .plant,_ | .crown,_ => True
  | .gene u,s => Support I u s
  | .upper a,s | .lower a,s | .tip a,s => a = s

omit [DecidableEq S] in
theorem info_link {x y : Socket V S} {s : S} (e : link I x y) :
    info I y s → info I x s := by
  intro hs
  cases y with
  | plant => exact e.elim
  | crown => rw [show x = .plant from e];trivial
  | gene v =>
    rw [show x = attach I v from e]
    by_cases h : Top I v
    · rw [attach_top I h]
      trivial
    · rw [attach,ite_eq_right h]
      have vr : VEdge I (I.parent v) v := by
        apply (attach_gene I).mp
        simp [attach,h]
      exact support_mono I (.single vr) hs
  | upper a =>
    cases (show a = s from hs)
    rcases e with rfl|⟨u,rfl,⟨l,h⟩|⟨_,h⟩⟩
    · trivial
    · exact ⟨u,l,.refl,h⟩
    · rw [← h]
      exact guide_spec I u
  | lower a =>
    cases (show a = s from hs)
    rcases e with rfl|⟨u,rfl,l,h⟩
    · rfl
    · exact ⟨u,l,.refl,h⟩
  | tip a =>
    rw [show x = .lower a from e]
    exact hs

omit [DecidableEq S] in
theorem info_path {x y : Socket V S} {s : S} (p : (net I).path x y) :
    info I y s → info I x s := by
  induction p with
  | refl => exact id
  | tail _ e ih => exact fun h => ih (info_link I e h)

omit [DecidableEq S] in
/-- `lem:forksupport` The paired hybrid network preserves every vertical species set exactly. -/
theorem exact_support : ExactSupport I (net I) (image I) := by
  intro v s
  constructor
  · intro p
    have h := info_path I (s := s) p rfl
    by_cases l : I.event v = .leaf
    · rw [lf I v l] at h
      exact ⟨v,l,.refl,h⟩
    · rw [vf I v l] at h
      exact h
  · rintro ⟨u,hu,p,rfl⟩
    have hp := advance I p
    rw [lf I u hu] at hp
    exact hp

end Forks

end
end GhostTransfer
