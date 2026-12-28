module

public import GhostTransfer.ForkTheory

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

omit [DecidableEq S] in
theorem Host.Regular.standard {W : Type} [Fintype W] {N : Host W S} (ok : N.Regular) :
    N.Standard := by
  refine ⟨ok.species_count,ok.ends,ok.acyclic,ok.reachable,ok.dates,ok.root,ok.stem,
    ok.labels,ok.tips,?_⟩
  intro x hx hp ht
  rcases ok.internal x hx hp ht with p|⟨h,s,e⟩
  · exact .inl p
  · exact .inr ⟨h,by rw [e,card_singleton]⟩

omit [DecidableEq S] in
theorem disjoint_arcs {W : Type} [Fintype W] {N : Host W S} (ok : N.Standard)
    {e f : W × W} {t : ℚ} (he : N.arcDay e t) (hf : N.arcDay f t) (en : e ≠ f) :
    ¬ N.above (.inr e) (.inr f) := by
  have aux : ∀ {x y}, N.path x y → N.day x ≤ N.day y := by
    intro x y h
    induction h with
    | refl => exact le_rfl
    | tail _ p ih => exact ih.trans (ok.dates _ _ p).le
  rintro (h|p)
  · exact en (Sum.inr.inj h)
  · exact not_lt_of_ge (aux p) (hf.2.1.trans he.2.2)

omit [DecidableEq S] in
/-- `lem:contemporary` Every recipient arc is concurrent with and incomparable to the donor arc. -/
theorem contemporary {W : Type} [Fintype W] (N : Host W S) (μ : V → Locus W)
    (γ : V → ℚ) (L : V → W × W) (ok : N.Standard) (r : Dated I N μ γ L)
    {v : V} (h : I.crossed v = true) :
    ∃ e, μ (I.parent v) = .inr e ∧ N.arcDay e (γ (I.parent v)) ∧
      N.arcDay (L v) (γ (I.parent v)) ∧ ¬ N.above (.inr e) (.inr (L v)) ∧
      ¬ N.above (.inr (L v)) (.inr e) := by
  obtain ⟨e,he,hd⟩ := r.events _ (parent_internal I (transferred_ne_root I h))
    (by simp [I.transfer_source v h])
  obtain ⟨n,_,ld,lp⟩ := r.crosses _ h
  have ne : e ≠ L v := by
    intro eq
    rw [he,eq] at n
    exact n lp
  exact ⟨e,he,hd,ld,disjoint_arcs ok hd ld ne,disjoint_arcs ok ld hd ne.symm⟩

omit [Fintype S] [DecidableEq S] in
/-- `lem:safe` Leaf images, vertical order and transfer incomparability force leaf safety. -/
theorem leaf_safe {W : Type} (N : Host W S) (μ : V → Locus W)
    (leaves : ∀ v, I.event v = .leaf → μ v = .inl (N.tip (I.species v)))
    (vertical : ∀ u v, Relation.TransGen (VEdge I) u v → N.above (μ u) (μ v))
    (cross : ∀ v, I.crossed v = true → ¬ N.above (μ (I.parent v)) (μ v)) : Safe I := by
  rintro v h l ⟨w,hw,p,eq⟩
  have ne : I.parent v ≠ w := fun e => parent_internal I
    (transferred_ne_root I h) (e.symm ▸ hw)
  have a := vertical _ _ (Relation.TransGen.tail'_iff.mpr
    ((Relation.ReflTransGen.cases_tail p).resolve_left ne.symm))
  rw [leaves _ hw,eq,← leaves _ l] at a
  exact cross v h a

/-- `thm:general` The leaf obstruction characterizes existence without disjointness assumptions. -/
theorem possible_iff (hs : 2 ≤ Fintype.card S) : Possible I ↔ Safe I := by
  constructor
  · rintro ⟨W,_,N,μ,γ,L,_,r⟩
    exact leaf_safe I N μ r.leaves (fun _ _ e => (r.vertical _ _ e).1)
      (fun _ h => (r.crosses _ h).1)
  · intro h
    obtain ⟨n,r,_⟩ := Forks.construction I hs h
    exact ⟨Socket V S,inferInstance,Forks.net I,Forks.image I,geneTime I,Forks.arrival I,n,r⟩

end
end GhostTransfer
