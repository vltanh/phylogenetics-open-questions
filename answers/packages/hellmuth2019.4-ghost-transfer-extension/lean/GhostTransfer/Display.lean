module

public import GhostTransfer.Lineage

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

def colour {n : ℕ} (I : Input V S) : Site n V S → S → Prop
  | .plant, _ => True
  | .crown _, _ => True
  | .branch u,s => Support I u s
  | .hybrid t,s => t = s
  | .species t,s => t = s

omit [Fintype S] in
theorem aim_colour (v : V) (s : S) : colour I (A.aim v) s ↔ Support I v s := by
  rw [A.support v s,aim]
  cases A.front v
  · rfl
  · rename_i t
    change colour I (A.terminal t) s ↔ t = s
    unfold terminal
    split <;> rfl

omit [Fintype S] in
theorem finish_colour (v : V) (s : S) :
    colour I (finish (A.image v)) s ↔ Support I v s := by
  unfold image
  split
  · rename_i hl
    rw [A.support v s,A.leaf v hl]
    rfl
  split
  · rfl
  · exact A.aim_colour v s

theorem colour_edge {x y : Site A.height V S} (e : A.host.edge x y) {s : S} :
    colour I y s → colour I x s := by
  rcases e with ⟨i,_,rfl,rfl⟩|⟨v,rfl,rfl⟩|⟨t,_,rfl,rfl⟩
  · intro _
    unfold previousGate
    split <;> trivial
  · intro h
    rcases A.entry_cases v with ⟨hb,_⟩|⟨u,w,he,_⟩
    · rw [hb,base]
      split <;> trivial
    · rw [he]
      exact support_mono I (A.home he).2.1 ((A.aim_colour v s).mp h)
  · exact id

theorem colour_path {x y : Site A.height V S} (p : A.host.path x y) {s : S} :
    colour I y s → colour I x s := by
  induction p with
  | refl => exact id
  | tail _ e ih => exact fun h => ih (A.colour_edge e h)

/-- `thm:exact` The species below each projected image equal its vertical support. -/
theorem exact_support (d : Diverse I) : ExactSupport I A.host A.image := by
  intro v s
  constructor
  · intro h
    exact (A.finish_colour v s).mp (A.colour_path h rfl)
  · rintro ⟨w,hw,hp,rfl⟩
    have h := A.above_finish (A.above_path d hp)
    rw [A.leaf_placed hw] at h
    exact h

/-- `lem:apart` Images of disjoint supports cannot be ordered. -/
theorem separate {u v : V} (h : ∀ s, ¬(Support I u s ∧ Support I v s)) :
    ¬ A.host.above (A.image u) (A.image v) := by
  intro p
  obtain ⟨s,hs⟩ := support_nonempty I v
  have h' := A.colour_path (A.above_finish p) ((A.finish_colour v s).mpr hs)
  exact h s ⟨(A.finish_colour u s).mp h',hs⟩

theorem monotone {x y : Site A.height V S} (p : A.host.path x y) :
    A.host.day x ≤ A.host.day y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (A.rising _ _ e).le

theorem finish_after (v : V) : geneTime I v ≤ A.host.day (finish (A.image v)) := by
  cases h : A.image v with
  | inl z => exact (A.synced h).le
  | inr e =>
    have l : I.event v ≠ .leaf := fun l => by rw [A.leaf_placed l] at h; contradiction
    have s : I.event v ≠ .speciation := fun s => by rw [A.spec_placed s] at h; contradiction
    rw [A.other_placed l s] at h
    cases h
    exact (A.arc_time l s).2.2.le

omit [Fintype S] in
theorem wire_ne {v : V} (h : I.crossed v = true) :
    A.incoming (I.parent v) ≠ A.incoming v := by
  intro eq
  have diff : A.front (I.parent v) = A.front v := by
    by_contra ne
    exact A.aim_diff ne (congrArg Prod.snd eq)
  have e : A.entry (I.parent v) = A.entry v := congrArg Prod.fst eq
  have a : active I := ⟨v,h⟩
  rw [A.enter_top (.inr h),base,ite_eq_left a] at e
  rcases A.entry_cases (I.parent v) with ⟨hb,w,tw,p,f⟩|⟨u,w,eu,_⟩
  · rw [hb,base,ite_eq_left a] at e
    have lv := (A.fixed_path p).trans (Site.crown.inj e)
    have vw := A.unique w v tw (.inr h) lv (f.trans diff)
    subst w
    exact not_lt_of_ge (vreache_depth I p) (I.parent_depth _ (transferred_ne_root I h))
  · rw [eu] at e
    contradiction

/-- `lem:across` Distinct component arcs separate even overlapping transfer supports. -/
theorem across (d : Diverse I) (a : Safe I) {v : V} (h : I.crossed v = true) :
    ¬ A.host.above (A.image (I.parent v)) (A.image v) ∧
    ¬ A.host.above (A.image v) (A.image (I.parent v)) := by
  have l := parent_internal I (transferred_ne_root I h)
  have s : I.event (I.parent v) ≠ .speciation := by simp [I.transfer_source v h]
  have inside := A.arc_time l s
  have landing := A.landing_time h
  have no : ¬ A.host.path (finish (A.image (I.parent v))) (A.entry v) := by
    rw [A.other_placed l s]
    exact fun p => not_lt_of_ge (A.monotone p) (landing.2.1.trans inside.2.2)
  have n : ¬ A.host.above (A.image (I.parent v)) (A.image v) := by
    by_cases leaf : I.event v = .leaf
    · intro p
      have below := A.above_finish p
      rw [A.leaf_placed leaf] at below
      exact a v h leaf ((A.exact_support d _ _).mp below)
    by_cases sp : I.event v = .speciation
    · intro p
      have below := A.above_finish p
      rw [A.spec_placed sp,finish] at below
      rcases Relation.ReflTransGen.cases_tail below with e|⟨x,px,ex⟩
      · have eq : A.aim (I.parent v) = .branch v := by
          rw [A.other_placed l s] at e
          exact e.symm
        have ff : A.front (I.parent v) = .inl v := by
          unfold aim terminal at eq
          split at eq
          · rename_i z hz
            cases eq
            exact hz
          · split_ifs at eq
        obtain ⟨_,r⟩ := Relation.ReflTransGen.cases_tail (A.front_inner ff).1
          |>.resolve_left (fun eq => ne_of_gt (I.parent_depth _ (transferred_ne_root I h)) (congrArg I.depth eq))
        exact top_incoming I r.2 (.inr h)
      · exact no (((A.to_branch x v).mp ex).2 ▸ px)
    · rw [A.other_placed leaf sp]
      rintro (e|p)
      · rw [A.other_placed l s] at e
        exact A.wire_ne h (Sum.inr.inj e)
      · exact no p
  refine ⟨n,?_⟩
  rintro (e|p)
  · exact n (.inl e.symm)
  · rw [A.other_placed l s] at p
    have lt := gene_edge_dated I (transferred_ne_root I h) rfl
    exact not_lt_of_ge (A.monotone p) ((inside.2.1.trans lt).trans_le (A.finish_after v))

/-- `thm:dated` Safety and diversity give a dated reconciliation with landing arcs. -/
theorem dated (d : Diverse I) (a : Safe I) :
    Dated I A.host A.image (geneTime I) A.incoming where
  leaves := fun _ h => A.leaf_placed h
  specs := fun _ h => A.distinct_children d h
  events := fun u l s => ⟨A.incoming u,A.other_placed l s,A.arc_time l s⟩
  vertical := fun _ _ h => A.ancestral d h
  crosses := fun v h => ⟨(A.across d a h).1,(A.across d a h).2,
    A.landing_time h,A.landing_above d v⟩
  increasing := fun _ _ h p => gene_edge_dated I h p
  sync := fun _ _ h => A.synced h

end Sketch

end
end GhostTransfer
