module
public import TreeNet.Maps
public import TreeNet.OutletCount
@[expose] public section
namespace TreeNet.Gene
open Finset
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Group a finite collection of assignments by its root coordinate. -/
theorem groupByRoot {A P : Type*} [Fintype A] [Fintype P] (atRoot : A → P)
    (valid : A → Prop) (test : P → Prop) :
    Nat.card {a : A // valid a ∧ test (atRoot a)} =
      mass (fun p => Nat.card {a : A // valid a ∧ atRoot a = p}) test := by
  classical
  unfold mass
  simp_rw [test_count]
  rw [show (∑ p : P, if test p then ∑ a : A, if valid a ∧ atRoot a=p then 1 else 0 else 0) =
      ∑ p : P, ∑ a : A, if test p ∧ valid a ∧ atRoot a=p then 1 else 0 by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : test p <;> simp [hp]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (atRoot a)]
  · by_cases h : valid a <;> by_cases t : test (atRoot a) <;> simp [h,t]
  · intro p _ ne; simp [Ne.symm ne]
  · simp

abbrev Fibre (N : Network V E) (T : Gene V) (p : Location V E) :=
  {f : Maps E T // Valid N T f ∧ root f = p}

private abbrev Child (N : Network V E) (ev : Event) (p : Location V E) (T : Gene V) :=
  {f : Maps E T // Valid N T f ∧ Lower N ev p (root f)}

private def childEquiv (N : Network V E) (ev : Event) (p : Location V E) {k : ℕ}
    (kids : Fin (k+2) → Gene V) (allowed : Allowed ev p) :
    Fibre N (.node ev k kids) p ≃
      {f : ∀ i, Child N ev p (kids i) // Branches N ev p (fun i => root (f i).val)} where
  toFun q := by
    obtain ⟨⟨q,f⟩,⟨_,each,split⟩,eq⟩ := q
    change q=p at eq; subst q
    exact ⟨fun i => ⟨f i,each i⟩,split⟩
  invFun q := ⟨(p,fun i => (q.val i).val), ⟨allowed,fun i => (q.val i).property,q.property⟩,rfl⟩
  left_inv q := by
    obtain ⟨⟨q,f⟩,_,eq⟩ := q
    change q=p at eq; subst q; rfl
  right_inv _ := rfl

private theorem childCount (N : Network V E) (ev : Event) (p : Location V E) (T : Gene V)
    (ih : ∀ q, table N T q = Nat.card (Fibre N T q)) :
    Nat.card (Child N ev p T) = mass (table N T) (Lower N ev p) := by
  let := mapsFintype (E := E) T
  rw [show table N T = fun q => Nat.card (Fibre N T q) from funext ih]
  exact groupByRoot root (Valid N T) (Lower N ev p)

private theorem singletonCount [DecidableEq V] (N : Network V E) (v u : V) (T : Gene V)
    (ih : ∀ q, table N T q = Nat.card (Fibre N T q)) :
    Nat.card {a : Child N .speciation (.inl v) T // outlets N v (root a.val) = {u}} =
      mass (table N T) (fun p => N.Strict (.inl v) p ∧ outlets N v p = {u}) := by
  let := mapsFintype (E := E) T
  let f : {a : Child N .speciation (.inl v) T // outlets N v (root a.val) = {u}} ≃
      {a : Maps E T // Valid N T a ∧ N.Strict (.inl v) (root a) ∧ outlets N v (root a) = {u}} :=
    ⟨fun a => ⟨a.val.val,a.val.property.1,a.val.property.2,a.property⟩,
      fun a => ⟨⟨a.val,a.property.1,a.property.2.1⟩,a.property.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr f,show table N T = fun q => Nat.card (Fibre N T q) from funext ih]
  exact groupByRoot root (Valid N T) (fun p : Location V E => N.Strict (.inl v) p ∧ outlets N v p = {u})

omit [Fintype V] [Fintype E] in
private theorem impossible (N : Network V E) (ev : Event) (p : Location V E) {k : ℕ}
    (kids : Fin (k+2) → Gene V) (h : ¬ Allowed ev p) :
    Nat.card (Fibre N (.node ev k kids) p) = 0 := by
  have : IsEmpty (Fibre N (.node ev k kids) p) := ⟨fun q => by
    obtain ⟨⟨w,f⟩,⟨ok,_⟩,eq⟩ := q
    change w=p at eq; exact h (eq ▸ ok)⟩
  exact Nat.card_of_isEmpty

/-- Exactness of every conditional table cell for literal location assignments
to every occurrence of a node in the specified event-labelled gene tree. -/
theorem table_eq_card (N : Network V E) (T : Gene V) (p : Location V E) :
    table N T p = Nat.card (Fibre N T p) := by
  classical
  induction T generalizing p with
  | leaf s =>
    change (if p=.inl s then 1 else 0) = Nat.card {q : Location V E // q = .inl s ∧ q=p}
    by_cases h : p=.inl s
    · subst p
      let : Unique {q : Location V E // q=.inl s ∧ q=.inl s} :=
        ⟨⟨⟨.inl s,rfl,rfl⟩⟩,fun q=>Subtype.ext q.property.1⟩
      simp
    · have : IsEmpty {q : Location V E // q=.inl s ∧ q=p} :=
        ⟨fun q=>h (q.property.2.symm.trans q.property.1)⟩
      simp [h]
  | node ev k kids ih =>
    let (i : Fin (k+2)) := mapsFintype (E := E) (kids i)
    cases ev <;> cases p with
    | inr e =>
      first
      | exact (impossible N .speciation (.inr e) kids id).symm
      | rw [Nat.card_congr (childEquiv N .duplication (.inr e) kids trivial)]
        change (∏ i, mass _ _) = Nat.card {f : ∀ i, Child N .duplication (.inr e) (kids i) // True}
        have trivEquiv : {f : ∀ i, Child N .duplication (.inr e) (kids i) // True} ≃
            (∀ i, Child N .duplication (.inr e) (kids i)) :=
          ⟨Subtype.val,fun x=>⟨x,trivial⟩,fun _=>rfl,fun _=>rfl⟩
        rw [Nat.card_congr trivEquiv,Nat.card_pi]
        exact Finset.prod_congr rfl (fun i _ => (childCount N .duplication (.inr e) _ (ih i)).symm)
    | inl v =>
      first
      | exact (impossible N .duplication (.inl v) kids id).symm
      | rw [Nat.card_congr (childEquiv N .speciation (.inl v) kids trivial)]
        let out (i : Fin (k+2)) (f : Child N .speciation (.inl v) (kids i)) :=
          outlets N v (root f.val)
        have witness (i) (a : Child N .speciation (.inl v) (kids i)) : (out i a).Nonempty := by
          obtain ⟨u,hu⟩ := N.strong_outlet v (root a.val) a.property.2
          exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
        have eqP : ∀ f : ∀ i, Child N .speciation (.inl v) (kids i),
            Branches N .speciation (.inl v) (fun i=>root (f i).val) ↔ Separates out f := by
          intro f
          simp [Branches,Separates,out,outlets]
        rw [Nat.card_congr (Equiv.subtypeEquivRight eqP),speciation_count out witness]
        change (∏ i, mass _ _) - ∑ u : V, ∏ i, mass _ _ = _
        congr 1
        · exact Finset.prod_congr rfl (fun i _ => (childCount N .speciation (.inl v) _ (ih i)).symm)
        · exact Finset.sum_congr rfl (fun u _=> Finset.prod_congr rfl
            (fun i _ => (singletonCount N v u _ (ih i)).symm))

/-- Counts distinct location maps, without counting their path witnesses. -/
theorem count_maps (N : Network V E) (T : Gene V) :
    ∑ p, table N T p = Nat.card {f : Maps E T // Valid N T f} := by
  classical
  let := mapsFintype (E := E) T
  let f : {a : Maps E T // Valid N T a} ≃ {a : Maps E T // Valid N T a ∧ True} :=
    ⟨fun a=>⟨a.val,a.property,trivial⟩,fun a=>⟨a.val,a.property.1⟩,fun _=>rfl,fun _=>rfl⟩
  rw [Nat.card_congr f, groupByRoot root (Valid N T) (fun _ => True)]
  simp [mass,table_eq_card,Fibre]

theorem decision_iff (N : Network V E) (T : Gene V) :
    (0 < ∑ p, table N T p) ↔ ∃ f : Maps E T, Valid N T f := by
  classical
  let := mapsFintype (E := E) T
  rw [count_maps]
  simp [Nat.card_eq_fintype_card,Fintype.card_pos_iff,nonempty_subtype]

end TreeNet.Gene
