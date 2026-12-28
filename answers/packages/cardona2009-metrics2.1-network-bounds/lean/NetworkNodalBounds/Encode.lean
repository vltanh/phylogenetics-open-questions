module

public import NetworkNodalBounds.Events
public import NetworkNodalBounds.Relabel

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

namespace Wires
variable (a : Wires N)

theorem earlier (e : a.owner u = a.owner v) (ht : a.slot u < a.slot v) :
    follows N a.pick u v := by
  have hn : v ≠ u := fun he => ht.ne (congrArg a.slot he.symm)
  exact (a.same_line e).resolve_right (fun h => ht.not_gt (a.slot_step h hn))

theorem leads (h : thread N a.pick u v) : a.plan.along (a.post u) (a.post v) := by
  refine ⟨a.selected h,a.step h,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := a.post_surj z
  intro e ht
  have f := a.earlier (u:=u) (v:=w) e.symm ht
  have hn : u ≠ w := fun he => (show a.slot u < a.slot w from ht).ne (congrArg a.slot he)
  obtain ⟨x,hx,hf⟩ := f.cases_head.resolve_left hn
  have he := hx.2.symm.trans h.2
  subst x
  by_cases hh : v = w
  · rw [hh]
  exact (a.slot_step hf hh).le

theorem starts (i) : a.plan.start (a.post (a.first i)) := by
  intro y
  obtain ⟨w,rfl⟩ := a.post_surj y
  intro he
  have hf := a.first_reaches ((show a.owner w = a.owner (a.first i) from he).trans
    (a.first_owner _))
  by_cases eq : a.first i = w
  · rw [eq]
  exact (a.slot_step hf eq).le

theorem crosses (h : N.arc u (a.first i) = true) :
    a.plan.cross (a.post u) (a.post (a.first i)) := by
  refine ⟨?_,?_,a.starts i⟩
  · change a.encode.feed (a.owner u) (a.owner (a.first i)) = true
    rw [a.first_owner]
    exact (a.feed _ _).mpr ⟨u,rfl,h⟩
  change (a.rank (a.owner (a.first i))).val = a.slot u
  rw [a.first_owner,a.parent_rank h]

theorem step_onto (h : a.plan.along (a.post u) (a.post v)) : N.arc u v = true := by
  have f := a.earlier (u:=u) (v:=v) h.1 h.2.1
  have hn : u ≠ v := fun he => (show a.slot u < a.slot v from h.2.1).ne (congrArg a.slot he)
  obtain ⟨x,hx,hf⟩ := f.cases_head.resolve_left hn
  have he := a.plan.single_out h (a.leads hx)
  exact a.post_inj he ▸ hx.1

theorem cross_onto (h : a.plan.cross (a.post u) (a.post v)) : N.arc u v = true := by
  obtain ⟨x,hx,he⟩ := (a.feed (a.owner u) (a.owner v)).mp h.1
  have hun := a.identical hx ((a.parent_rank he).symm.trans h.2.1)
  have hv : a.post v = a.post (a.first (a.owner v)) :=
    (a.plan.start_eq h.2.2 rfl).trans
      (a.plan.start_eq (a.starts (a.owner v)) (a.first_owner _)).symm
  rw [a.post_inj hv,← hun]
  exact he

theorem edge (u v) : N.arc u v = a.plan.net.arc (a.post u) (a.post v) := by
  rw [Bool.eq_iff_iff,a.plan.edge]
  constructor
  · intro he
    by_cases e : a.owner u = a.owner v
    · exact Or.inl (a.leads ⟨he,(a.step_iff he).mp e⟩)
    have hv := a.cross he e
    have hh : N.arc u (a.first (a.owner v)) = true := by rw [← hv];exact he
    have hh' := a.crosses hh
    rw [← hv] at hh'
    exact Or.inr hh'
  rintro (h|h)
  · exact a.step_onto h
  exact a.cross_onto h

theorem realize : ∃ e, Relabel N a.plan.net e := by
  have hr : a.post N.root = a.plan.net.root := by
    have hs := a.starts (a.owner N.root)
    rw [a.root_first] at hs
    exact a.plan.start_eq hs rfl
  exact ⟨Equiv.ofBijective a.post ⟨a.post_inj,a.post_surj⟩,hr,a.post_tip,a.edge⟩

end Wires

end NetworkNodalBoundsChallenge
