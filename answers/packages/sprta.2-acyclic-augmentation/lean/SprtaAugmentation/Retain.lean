module

public import SprtaAugmentation.Main
public import SprtaAugmentation.RetainDefs

@[expose] public section

namespace SprtaAugmentation

open Finset

variable {E : Type*} {R : E → E → Prop}

theorem restriction {S T : Finset E} (sub : T ⊆ S) (ok : Acyclic (Restrict R S)) :
    Acyclic (Restrict R T) := by
  exact acyclic_mono ok (fun _ _ h => ⟨h.1, sub h.2.1, sub h.2.2⟩)

theorem sink_exists (S : Finset E) (hne : S.Nonempty) (ok : Acyclic (Restrict R S)) :
    ∃ x ∈ S, ∀ y ∈ S, ¬R x y := by
  classical
  let d := fun x => S.filter (Walk (Restrict R S) x)
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image (fun i => (d i).card) hne
  refine ⟨x, hx, fun y hy xy => ?_⟩
  have step : Restrict R S x y := ⟨xy, hx, hy⟩
  refine (not_lt_of_ge (hmin y hy)) (card_lt_card ⟨?_, ?_⟩)
  · intro z hz
    obtain ⟨a, b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨a, .cons step b⟩
  · intro sub
    have : x ∈ d y := sub (show x ∈ d x from mem_filter.mpr ⟨hx, .nil x⟩)
    exact ok step (mem_filter.mp this).2

variable [DecidableEq E]

/-- `lem:sink` A nonempty acyclic subset has a removable sink. -/
theorem sink_rule (S : Finset E) (hne : S.Nonempty) :
    Acyclic (Restrict R S) ↔
    ∃ x ∈ S, (∀ y ∈ S, ¬R x y) ∧ Acyclic (Restrict R (S.erase x)) := by
  constructor
  · intro ok
    obtain ⟨x, hx, out⟩ := sink_exists S hne ok
    exact ⟨x, hx, out, restriction (erase_subset _ _) ok⟩
  · rintro ⟨x, _, out, ok⟩ a b hab hba
    have not_x : ∀ i j, Restrict R S i j → i ≠ x := by
      rintro _ j h rfl
      exact out j h.2.2 h.1
    have lift : ∀ {i j}, Walk (Restrict R S) i j → j ≠ x →
        i ≠ x ∧ Walk (Restrict R (S.erase x)) i j := by
      intro i j w
      induction w with
      | nil i => exact fun n => ⟨n, .nil i⟩
      | @cons i j k s _ ih =>
        intro n
        obtain ⟨nj, w⟩ := ih n
        have ni := not_x _ _ s
        exact ⟨ni, .cons ⟨s.1, mem_erase.mpr ⟨ni, s.2.1⟩, mem_erase.mpr ⟨nj, s.2.2⟩⟩ w⟩
    have na := not_x _ _ hab
    obtain ⟨nb, w⟩ := lift hba na
    exact ok ⟨hab.1, mem_erase.mpr ⟨na, hab.2.1⟩, mem_erase.mpr ⟨nb, hab.2.2⟩⟩ w

/-- `lem:sink` The sink recurrence recognizes exactly the acyclic masks. -/
theorem table_exact (good : Finset E → Prop) (tab : Table R good) (S : Finset E) :
    good S ↔ Acyclic (Restrict R S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | hs
    · exact iff_of_true tab.1 (by intro x y h; exact False.elim (notMem_empty _ h.2.1))
    rw [tab.2 _ hs, sink_rule S hs]
    exact exists_congr fun x => and_congr_right fun hx =>
      and_congr_right fun _ => ih _ (erase_ssubset hx)

/-- `lem:sink` The weight update by one bit is exact. -/
theorem mass_step (w : E → ℚ) (S : Finset E) (e : E) (he : e ∈ S) :
    mass w S = mass w (S.erase e) + w e := by
  exact (S.sum_erase_add w he).symm

omit [DecidableEq E] in
/-- `thm:optimum` The empty mask guarantees existence of a component optimum. -/
theorem best_exists (good : Finset E → Prop) (empty : good ∅) (w : E → ℚ)
    (c : Finset E) : ∃ s, Best good w c s := by
  classical
  have h : (c.powerset.filter good).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), empty⟩⟩
  obtain ⟨s, hs, opt⟩ := exists_max_image _ (mass w) h
  obtain ⟨hc, ok⟩ := mem_filter.mp hs
  exact ⟨s, mem_powerset.mp hc, ok, fun t sub yes => opt _ (mem_filter.mpr
    ⟨mem_powerset.mpr sub, yes⟩)⟩

variable {C : Finset (Finset E)}

omit [DecidableEq E] in
theorem same_component (parts : Components R C) {c d : Finset E} (hc : c ∈ C)
    (hd : d ∈ C) {i : E} (ic : i ∈ c) (id : i ∈ d) : c = d := by
  ext y
  rw [parts.2 c hc i ic y, parts.2 d hd i id y]

theorem sum_components (parts : Components R C) (w : E → ℚ)
    (f : Finset E → Finset E) (sub : ∀ c ∈ C, f c ⊆ c) :
    mass w (C.biUnion f) = ∑ c ∈ C, mass w (f c) := by
  apply sum_biUnion
  intro c hc d hd ne
  apply disjoint_left.mpr
  intro i ic id
  exact ne (same_component parts hc hd (sub _ hc ic) (sub _ hd id))

/-- `thm:optimum` A closed walk lies in a single strong component. -/
theorem component_cycles (parts : Components R C)
    (f : Finset E → Finset E) (sub : ∀ c ∈ C, f c ⊆ c) :
    Acyclic (Restrict R (C.biUnion f)) ↔ ∀ c ∈ C, Acyclic (Restrict R (f c)) := by
  constructor
  · intro ok c hc
    exact restriction (fun _ hi => mem_biUnion.mpr ⟨_, hc, hi⟩) ok
  intro localAC x y h w
  obtain ⟨c, hc, hx⟩ := mem_biUnion.mp h.2.1
  have ins : ∀ i ∈ C.biUnion f, Same R x i → i ∈ f c := by
    intro i hi b
    obtain ⟨d, hd, id⟩ := mem_biUnion.mp hi
    rw [same_component parts hc hd ((parts.2 _ hc x (sub _ hc hx) i).mpr b) (sub _ hd id)]
    exact id
  have lift : ∀ {i}, Walk (Restrict R (C.biUnion f)) i x → Walk R x i →
      i ∈ C.biUnion f → i ∈ f c ∧ Walk (Restrict R (f c)) i x := by
    intro i walk
    generalize eq : x = j at walk
    induction walk with
    | nil a =>
      intro _ _
      subst a
      exact ⟨hx, .nil _⟩
    | @cons a b j edge rest ih =>
      intro pre ha
      have after := rest.mono (S := R) (fun _ _ r => r.1)
      subst j
      have ia := ins _ ha ⟨pre, .cons edge.1 after⟩
      obtain ⟨ib, tail⟩ := ih rfl (pre.append (.single edge.1)) edge.2.2
      exact ⟨ia, .cons ⟨edge.1, ia, ib⟩ tail⟩
  obtain ⟨hy, back⟩ := lift w (.single h.1) h.2.2
  exact localAC _ hc ⟨h.1, hx, hy⟩ back

/-- `thm:optimum` Optimal local masks give a global optimum. -/
theorem optimum_union (parts : Components R C) (good : Finset E → Prop)
    (tab : Table R good) (w : E → ℚ) (f : Finset E → Finset E)
    (best : ∀ c ∈ C, Best good w c (f c)) :
    Acyclic (Restrict R (C.biUnion f)) ∧
    ∀ S, Acyclic (Restrict R S) → mass w S ≤ mass w (C.biUnion f) := by
  have sub := fun c hc => (best c hc).1
  refine ⟨(component_cycles parts f sub).mpr fun c hc =>
    (table_exact good tab _).mp (best _ hc).2.1, ?_⟩
  intro S ok
  let g := fun c => c ∩ S
  have total : S = C.biUnion g := by
    ext i
    constructor
    · intro hi
      obtain ⟨c, hc, ic⟩ := parts.1 i
      exact mem_biUnion.mpr ⟨c, hc, mem_inter.mpr ⟨ic, hi⟩⟩
    · intro hi
      obtain ⟨_, _, h⟩ := mem_biUnion.mp hi
      exact (mem_inter.mp h).2
  rw [total, sum_components parts w g (fun _ _ => inter_subset_left),
    sum_components parts w f sub]
  exact sum_le_sum fun c hc => (best c hc).2.2 _ inter_subset_left
    ((table_exact good tab _).mpr (restriction inter_subset_right ok))

omit [DecidableEq E] in
theorem restrict_interaction {V : Type*} (base : V → V → Prop) (hb : Acyclic base)
    (tail head : E → V) (S : Finset E) :
    Acyclic (Augmented base (fun e => e ∈ S) tail head) ↔
      Acyclic (Restrict (fun e f => Walk base (head e) (tail f)) S) := by
  rw [interaction_criterion _ _ _ _ hb]
  apply iff_of_eq
  apply congrArg Acyclic
  funext e f
  simp [Interaction, Restrict, and_assoc, and_comm]

/-- `thm:optimum` The optimizer retains maximum weight on an acyclic augmentation. -/
theorem optimal_retention {V : Type*} (base : V → V → Prop) (hb : Acyclic base)
    (tail head : E → V) (parts : Components (fun e f => Walk base (head e) (tail f)) C)
    (good : Finset E → Prop) (tab : Table (fun e f => Walk base (head e) (tail f)) good)
    (w : E → ℚ) (f : Finset E → Finset E) (best : ∀ c ∈ C, Best good w c (f c)) :
    Acyclic (Augmented base (fun e => e ∈ C.biUnion f) tail head) ∧
    ∀ S : Finset E, Acyclic (Augmented base (fun e => e ∈ S) tail head) →
      mass w S ≤ mass w (C.biUnion f) := by
  simpa only [restrict_interaction base hb tail head] using
    optimum_union parts good tab w f best

end SprtaAugmentation
