module

public import GeneratorGrowth.Graphs
public import GeneratorGrowth.FiniteCounting

@[expose] public section
noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype V] in
theorem forget_value (O : OrderedRaw V) (u v : V) :
    (forget O u v).val =
      (if O u 0 = some v then 1 else 0) + (if O u 1 = some v then 1 else 0) := by
  classical
  change (univ.filter (fun j : Fin 2 => O u j = some v)).card = _
  exact (Finset.natCast_card_filter (R := ℕ) (fun j : Fin 2 => O u j = some v) univ).trans
    (Fin.sum_univ_two _)

omit [Fintype V] in
theorem forget_edge (O : OrderedRaw V) (u v : V) :
    Edge (forget O) u v ↔ ∃ j, O u j = some v := by
  classical
  rw [Edge, forget_value]
  constructor
  · by_cases h0 : O u 0 = some v
    · exact fun _ => ⟨0, h0⟩
    · by_cases h1 : O u 1 = some v
      · exact fun _ => ⟨1, h1⟩
      · simp [h0, h1]
  · rintro ⟨j, hj⟩
    fin_cases j <;> simp_all

theorem forget_outdegree (O : OrderedRaw V) (u : V) :
    outdegree (forget O) u =
      (if O u 0 = none then 0 else 1) + (if O u 1 = none then 0 else 1) := by
  classical
  unfold outdegree
  simp only [forget_value, sum_add_distrib]
  cases O u 0 <;> cases O u 1 <;> simp [eq_comm]

theorem typed_degrees {t : V → Kind} {O : OrderedRaw V} (h : Typed t O) (v : V) :
    indegree (forget O) v = (t v).input ∧
      outdegree (forget O) v = (t v).output := by
  refine ⟨h.1 v, ?_⟩
  rw [forget_outdegree]
  have h0 := h.2 v 0
  have h1 := h.2 v 1
  cases ht : t v <;> simp [ht, Kind.output] at h0 h1 ⊢ <;> simp_all

theorem two_slot_row (f : V → ℕ) (hf : (∑ v, f v) ≤ 2) :
    ∃ a b : Option V,
      (b ≠ none → a ≠ none) ∧
      ∀ v, f v = (if a = some v then 1 else 0) + (if b = some v then 1 else 0) := by
  classical
  by_cases hz : (∑ v, f v) = 0
  · have hall : ∀ v, f v = 0 := by
      intro v
      have hv : f v ≤ ∑ w, f w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
      omega
    exact ⟨none, none, by simp, by intro v; simp [hall v]⟩
  · by_cases hone : ∑ v, f v = 1
    · obtain ⟨p, hp, hrest⟩ := sum_one_support f hone
      refine ⟨some p, none, by simp, ?_⟩
      intro v
      by_cases hv : v = p
      · subst v
        simp [hp]
      · simp [hrest v hv, Ne.symm hv]
    · have htwo : ∑ v, f v = 2 := by omega
      obtain ⟨p, hp⟩ := positive_sum_witness f (by omega)
      let f' : V → ℕ := fun v => f v - if v = p then 1 else 0
      have hsum : ∑ v, f' v = 1 := by
        have hpoint : ∀ v, f' v + (if v = p then 1 else 0) = f v := by
          intro v
          by_cases hv : v = p
          · subst v
            change f p - (if p = p then 1 else 0) + (if p = p then 1 else 0) = f p
            simp only [eq_self, ite_true]
            omega
          · simp [f', hv]
        have he := congrArg (fun F : V → ℕ => ∑ v, F v) (funext hpoint)
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at he
        omega
      obtain ⟨q, hq, hrest⟩ := sum_one_support f' hsum
      refine ⟨some p, some q, by simp, ?_⟩
      intro v
      have htail : f' v = if q = v then 1 else 0 := by
        by_cases hv : v = q
        · subst v; simp [hq]
        · simp [hrest v hv, Ne.symm hv]
      by_cases hv : v = p
      · subst v
        simp only [Option.some.injEq, eq_self, ite_true]
        change f p - (if p = p then 1 else 0) = _ at htail
        simp only [eq_self, ite_true] at htail
        omega
      · simp only [Option.some.injEq, ite_eq_right (Ne.symm hv), zero_add]
        simpa only [f', ite_eq_right hv, Nat.sub_zero] using htail

/-- Every source multigraph is the forgetful image of a typed ordered-outgoing graph. -/
theorem source_ordering {k : ℕ} {G : Raw V} (hG : SourceGood k G) :
    ∃ P : Ordered V k, forget P.1.2 = G := by
  classical
  have hrow : ∀ u, ∃ a b : Option V,
      (b ≠ none → a ≠ none) ∧
      ∀ v, (G u v).val = (if a = some v then 1 else 0) +
        (if b = some v then 1 else 0) := by
    intro u
    apply two_slot_row
    have ht := (vertexKind_degrees hG u).2
    cases hk : vertexKind G u <;> simp [hk, Kind.output] at ht <;>
      change (∑ v, (G u v).val) ≤ 2 <;> unfold outdegree at ht <;> omega
  choose a b hp he using hrow
  let O : OrderedRaw V := fun u j => if j = 0 then a u else b u
  have hO : forget O = G := by
    funext u v
    apply Fin.ext
    rw [forget_value]
    simpa [O] using (he u v).symm
  have ht : Typed (vertexKind G) O := by
    refine ⟨fun v => by rw [hO]; exact (vertexKind_degrees hG v).1.symm, ?_⟩
    intro v j
    have hdeg : (vertexKind G v).output = outdegree (forget O) v := by
      simpa only [hO] using (vertexKind_degrees hG v).2
    rw [forget_outdegree] at hdeg
    have hpre := hp v
    cases hk : vertexKind G v <;> fin_cases j <;>
      cases ha : a v <;> cases hb : b v <;>
      simp [O, hk, ha, hb, Kind.output] at hdeg hpre ⊢
  refine ⟨⟨(vertexKind G, O), ht, by simpa only [hO] using hG⟩, hO⟩

omit [Fintype V] [Fintype W] in
theorem ordered_iso_forget {P : (V → Kind) × OrderedRaw V}
    {Q : (W → Kind) × OrderedRaw W} (e : V ≃ W)
    (ho : ∀ v j, (P.2 v j).map e = Q.2 (e v) j) :
    ∀ u v, forget P.2 u v = forget Q.2 (e u) (e v) := by
  classical
  intro u v
  apply Fin.ext
  change (univ.filter (fun j : Fin 2 => P.2 u j = some v)).card =
    (univ.filter (fun j : Fin 2 => Q.2 (e u) j = some (e v))).card
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  simp only [mem_filter, mem_univ, true_and]
  rw [← ho u j]
  cases P.2 u j <;> simp [e.injective.eq_iff]

/-- A rooted ordered-outgoing multigraph is rigid, including when arcs are parallel. -/
theorem ordered_rigidity {k : ℕ} {P : Ordered V k} (e : Equiv.Perm V)
    (ho : ∀ v j, (P.1.2 v j).map e = P.1.2 (e v) j) : e = Equiv.refl V := by
  have he := ordered_iso_forget (P := P.1) (Q := P.1) e ho
  obtain ⟨r, hr⟩ := P.2.2.1
  have her : e r = r := root_unique hr (by
    rw [← (iso_degrees e he r).1]
    exact hr.1)
  have hstep : ∀ u v, e u = u → Edge (forget P.1.2) u v → e v = v := by
    intro u v hu huv
    obtain ⟨j, hj⟩ := (forget_edge P.1.2 u v).mp huv
    have h := ho u j
    rw [hu, hj] at h
    exact Option.some.inj h
  apply Equiv.ext
  intro v
  exact (root_reaches hr P.2.2.2.1 v).preserves (fun u => e u = u) hstep her

theorem ordered_maps_unique {k : ℕ} {P : Ordered V k} {Q : Ordered W k}
    (e f : V ≃ W)
    (he : ∀ v j, (P.1.2 v j).map e = Q.1.2 (e v) j)
    (hf : ∀ v j, (P.1.2 v j).map f = Q.1.2 (f v) j) : e = f := by
  have hauto : ∀ v j, (P.1.2 v j).map (e.trans f.symm) =
      P.1.2 ((e.trans f.symm) v) j := by
    intro v j
    have h₁ := congrArg (Option.map f.symm) (he v j)
    have h₂ := congrArg (Option.map f.symm) (hf (f.symm (e v)) j)
    rw [Equiv.apply_symm_apply] at h₂
    simpa [Option.map_map, Function.comp_def] using h₁.trans h₂.symm
  have hi := ordered_rigidity (P := P) (e.trans f.symm) hauto
  apply Equiv.ext
  intro v
  have h := congrArg (fun E : Equiv.Perm V => f (E v)) hi
  simpa using h

noncomputable def relabelOrdered {k : ℕ} (e : V ≃ W) (P : Ordered V k) : Ordered W k := by
  classical
  let Q := relabelOrderedRaw e P.1
  have ho : ∀ v j, (P.1.2 v j).map e = Q.2 (e v) j := by
    intro v j; simp [Q, relabelOrderedRaw]
  have hraw := ordered_iso_forget (P := P.1) (Q := Q) e ho
  refine ⟨Q, ⟨?_, ?_⟩, sourceGood_iso P.2.2 e hraw⟩
  · intro v
    have hd := (iso_degrees e hraw (e.symm v)).1
    simpa [Q, relabelOrderedRaw, P.2.1.1] using hd.symm
  · intro v j
    have hp := P.2.1.2 (e.symm v) j
    simpa [Q, relabelOrderedRaw] using hp

theorem relabelOrdered_iso {k : ℕ} (e : V ≃ W) (P : Ordered V k) :
    OrderedIso P.1 (relabelOrdered e P).1 := by
  refine ⟨e, ?_, ?_⟩
  · intro v; simp [relabelOrdered, relabelOrderedRaw]
  · intro v j; simp [relabelOrdered, relabelOrderedRaw]

theorem ordered_labelling_bound (k : ℕ) :
    Fintype.card (OrderedClass V k) * (Fintype.card V).factorial ≤
      Fintype.card (Ordered V k) := by
  classical
  let rep : OrderedClass V k → Ordered V k := Quotient.out
  have hrep (q : OrderedClass V k) : Quotient.mk _ (rep q) = q := Quotient.out_eq q
  let pack : OrderedClass V k × Equiv.Perm V → Ordered V k :=
    fun pair => relabelOrdered pair.2 (rep pair.1)
  have hpack (q : OrderedClass V k) (e : Equiv.Perm V) :
      Quotient.mk _ (pack (q, e)) = q := by
    have h : Quotient.mk (orderedSetoid k) (rep q) =
        Quotient.mk (orderedSetoid k) (pack (q, e)) :=
      Quotient.sound (show (orderedSetoid k).r (rep q) (pack (q, e)) from
        relabelOrdered_iso e (rep q))
    exact h.symm.trans (hrep q)
  have hi : Function.Injective pack := by
    rintro ⟨q, e⟩ ⟨r, f⟩ heq
    have hqr : q = r := by
      rw [← hpack q e, ← hpack r f, heq]
    subst r
    have he' : ∀ v j, ((rep q).1.2 v j).map e = (pack (q, e)).1.2 (e v) j := by
      intro v j; simp [pack, relabelOrdered, relabelOrderedRaw]
    have hf' : ∀ v j, ((rep q).1.2 v j).map f = (pack (q, e)).1.2 (f v) j := by
      rw [heq]
      intro v j; simp [pack, relabelOrdered, relabelOrderedRaw]
    have hef := ordered_maps_unique e f he' hf'
    simp [hef]
  simpa only [Fintype.card_prod, Fintype.card_perm] using Fintype.card_le_of_injective pack hi

/-- Forgetting port orders is surjective onto the original multigraph isomorphism classes. -/
theorem source_class_le_ordered (k : ℕ) :
    Fintype.card (SourceClass V k) ≤ Fintype.card (OrderedClass V k) := by
  classical
  let forgetClass : OrderedClass V k → SourceClass V k := Quotient.map
    (fun P => ⟨forget P.1.2, P.2.2⟩)
    (by
      rintro P Q ⟨e, _, ho⟩
      exact ⟨e, ordered_iso_forget e ho⟩)
  have hs : Function.Surjective forgetClass := by
    intro q
    induction q using Quotient.inductionOn with
    | h G =>
      obtain ⟨P, hp⟩ := source_ordering G.2
      refine ⟨Quotient.mk _ P, ?_⟩
      apply Quotient.sound
      exact ⟨Equiv.refl _, fun u v => by simpa using congrFun (congrFun hp u) v⟩
  exact Fintype.card_le_of_surjective forgetClass hs

end GeneratorGrowth
