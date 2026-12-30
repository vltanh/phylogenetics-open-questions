module

public import Regularization.ReachDefs

public noncomputable section

namespace Regularization

open Finset

variable {Leaf : Type*} [DecidableEq Leaf]

/-- Every defined LCA stands below a supported LCA that contains both its leaves. -/
theorem anchored_comparison_equivalence (table : MaskTable Leaf) (valid : Closed table)
    {p q : PairMask Leaf} {a b : Finset Leaf}
    (hp : table p = some a) (hq : table q = some b) :
    p.val ⊆ b ↔ a ⊆ b :=
  ⟨valid.2 q b hq p a hp, fun h => (valid.1 p a hp).trans h⟩

theorem sparse_observation_forces_mask_containment {table : MaskTable Leaf}
    {p q : PairMask Leaf} (comparison : Sparse table p q) (target : Finset Leaf)
    (hq : table q = some target) : p.val ⊆ target := by
  obtain ⟨_, a, b, ha, hb, h⟩ := comparison
  rwa [Option.some.inj (hb.symm.trans hq)] at h

theorem horn_closed_under_intersection {table : MaskTable Leaf} {a b : Finset Leaf}
    (ha : Obeys table a) (hb : Obeys table b) : Obeys table (a ∩ b) := by
  intro p mask row anchor
  exact subset_inter (ha _ _ row (anchor.trans inter_subset_left))
    (hb _ _ row (anchor.trans inter_subset_right))

section Closure

variable [Fintype Leaf]

private theorem mem_closeWith {rule : Finset Leaf → Prop} {seed : Finset Leaf} {x : Leaf} :
    x ∈ CloseWith rule seed ↔ ∀ target, seed ⊆ target → rule target → x ∈ target := by
  classical
  simp [CloseWith]

private theorem seed_subset_closeWith (rule : Finset Leaf → Prop) (seed : Finset Leaf) :
    seed ⊆ CloseWith rule seed :=
  fun _ hx => mem_closeWith.mpr fun _ hs _ => hs hx

private theorem closeWith_least {rule : Finset Leaf → Prop} {seed target : Finset Leaf}
    (contains : seed ⊆ target) (valid : rule target) :
    CloseWith rule seed ⊆ target :=
  fun _ hx => mem_closeWith.mp hx target contains valid

theorem least_horn_mask (table : MaskTable Leaf) {seed target : Finset Leaf}
    (contains : seed ⊆ target) (valid : Obeys table target) :
    CloseWith (Obeys table) seed ⊆ target :=
  closeWith_least contains valid

private theorem closeWith_obeys {table : MaskTable Leaf} {rule : Finset Leaf → Prop}
    (has_rules : ∀ target, rule target → Obeys table target) (seed : Finset Leaf) :
    Obeys table (CloseWith rule seed) := by
  intro p mask hrow hanchor x hx
  exact mem_closeWith.mpr fun target hs ht =>
    has_rules target ht p mask hrow (hanchor.trans (closeWith_least hs ht)) hx

private theorem closeWith_enable (table : MaskTable Leaf) (p : PairMask Leaf)
    (x : Leaf) (seed : Finset Leaf) : Enable table p x (CloseWith (Enable table p x) seed) := by
  refine ⟨closeWith_obeys (fun _ h => h.1) seed, ?_⟩
  intro hp
  exact mem_closeWith.mpr fun target hs ht => ht.2 (hp.trans (closeWith_least hs ht))

/-- Closing one additional leaf implication changes only rows containing its premise. -/
theorem one_extra_rule_closure (table : MaskTable Leaf) (p : PairMask Leaf)
    (x : Leaf) (old : Finset Leaf) (closed : Obeys table old) :
    CloseWith (Enable table p x) old =
      if p.val ⊆ old then CloseWith (Obeys table) (insert x old) else old := by
  by_cases h : p.val ⊆ old
  · rw [ite_eq_left h]
    apply Subset.antisymm
    · apply closeWith_least ((subset_insert x old).trans (seed_subset_closeWith _ _))
      exact ⟨closeWith_obeys (fun _ valid => valid) _, fun _ =>
        seed_subset_closeWith _ _ (mem_insert_self _ _)⟩
    · apply least_horn_mask
      · exact insert_subset_iff.mpr
          ⟨(closeWith_enable table p x old).2 (h.trans (seed_subset_closeWith _ _)),
           seed_subset_closeWith _ _⟩
      · exact (closeWith_enable table p x old).1
  · rw [ite_eq_right h]
    exact Subset.antisymm (closeWith_least Subset.rfl ⟨closed, fun hp => (h hp).elim⟩)
      (seed_subset_closeWith _ _)

theorem changed_mask_contains_new_leaf (table : MaskTable Leaf) (p : PairMask Leaf)
    (x : Leaf) {old : Finset Leaf} (closed : Obeys table old)
    (changed : CloseWith (Enable table p x) old ≠ old) :
    x ∈ CloseWith (Enable table p x) old := by
  have h : p.val ⊆ old := by
    by_contra hn
    exact changed (by rw [one_extra_rule_closure table p x old closed, ite_eq_right hn])
  exact (closeWith_enable table p x old).2 (h.trans (seed_subset_closeWith _ _))

private theorem expand_row {table : MaskTable Leaf} {p q : PairMask Leaf}
    {x : Leaf} {a : Finset Leaf} (h : table q = some a) :
    Expand table p x q = some (CloseWith (Enable table p x) a) := by
  simp [Expand, h]

private theorem expand_closed {table : MaskTable Leaf} (valid : Closed table)
    (p : PairMask Leaf) (x : Leaf) : Closed (Expand table p x) := by
  have source_row : ∀ q a, Expand table p x q = some a →
      ∃ old, table q = some old ∧ a = CloseWith (Enable table p x) old := by
    intro q a h
    cases hq : table q with
    | none => simp [Expand, hq] at h
    | some old => exact ⟨old, rfl, (Option.some.inj ((expand_row hq).symm.trans h)).symm⟩
  constructor
  · intro q a h
    obtain ⟨old, hq, rfl⟩ := source_row q a h
    exact (valid.1 q old hq).trans (seed_subset_closeWith _ _)
  · intro q b hq r a hr hanchor
    obtain ⟨oldq, _, rfl⟩ := source_row q b hq
    obtain ⟨oldr, hrowr, rfl⟩ := source_row r a hr
    have h := closeWith_enable table p x oldq
    exact closeWith_least (h.1 r oldr hrowr hanchor) h

end Closure

private theorem pair_eq_of_subset {p q : PairMask Leaf} (h : p.val ⊆ q.val) : p = q :=
  Subtype.ext (eq_of_subset_of_card_le h (by rw [p.property, q.property]))

theorem unsupported_pair_mask_is_new {table : MaskTable Leaf} {p : PairMask Leaf}
    (valid : Anchored table) (unsupported : table p = none) : p.val ∉ ClusterFamily table := by
  rintro (⟨x, hx⟩ | ⟨q, hq⟩)
  · have hc := p.property
    simp [hx] at hc
  · have h := pair_eq_of_subset (valid q p.val hq)
    simp [h, unsupported] at hq

theorem new_leaf_removes_old_cluster {table expanded : MaskTable Leaf}
    {old : Finset Leaf} {x : Leaf} (old_size : 2 ≤ old.card) (fresh : x ∉ old)
    (same : SameSupport table expanded)
    (originalsChange : ∀ p, table p = some old → expanded p ≠ some old)
    (changedContains : ∀ p a b, table p = some a → expanded p = some b →
      a ≠ b → x ∈ b) : old ∉ ClusterFamily expanded := by
  rintro (⟨z, rfl⟩ | ⟨p, hp⟩)
  · simp at old_size
  · obtain ⟨a, ha⟩ := (same p).mpr ⟨old, hp⟩
    have hne : a ≠ old := by
      rintro rfl
      exact originalsChange p ha hp
    exact fresh (changedContains p a old ha hp hne)

private theorem addSupport_closed {table : MaskTable Leaf} {p : PairMask Leaf}
    (valid : Closed table) : Closed (AddSupport table p) := by
  constructor
  · intro q a hq
    by_cases h : q = p
    · subst q
      simp [AddSupport] at hq
      simp [← hq]
    · exact valid.1 q a (by simpa [AddSupport, h] using hq)
  · intro q b hq r a hr hsub
    by_cases h : r = p
    · subst r
      simp [AddSupport] at hr
      simpa [← hr] using hsub
    · have hr' : table r = some a := by simpa [AddSupport, h] using hr
      by_cases h' : q = p
      · subst q
        simp [AddSupport] at hq
        have he := pair_eq_of_subset (by simpa [← hq] using hsub : r.val ⊆ p.val)
        exact (h he).elim
      · exact valid.2 q b (by simpa [AddSupport, h'] using hq) r a hr' hsub

private theorem sparse_of_extends {small large : MaskTable Leaf}
    (h : Extends small large) {p q : PairMask Leaf} (hs : Sparse small p q) :
    Sparse large p q := by
  obtain ⟨hoverlap, a, b, ha, hb, hsub⟩ := hs
  obtain ⟨a', ha', _⟩ := h p a ha
  obtain ⟨b', hb', hbb'⟩ := h q b hb
  exact ⟨hoverlap, a', b', ha', hb', hsub.trans hbb'⟩

private theorem exact_between {view : PairMask Leaf → PairMask Leaf → Prop}
    {small middle large : MaskTable Leaf} (hsmall : ExactView view small)
    (hlarge : ExactView view large) (hclosed : Closed middle)
    (hbelow : Extends small middle) (habove : Extends middle large) :
    ExactView view middle :=
  ⟨hclosed, fun p q =>
    ⟨fun h => (hlarge.2 p q).mp (sparse_of_extends habove h),
     fun h => sparse_of_extends hbelow ((hsmall.2 p q).mpr h)⟩⟩

private theorem addSupport_extends {table : MaskTable Leaf} {p : PairMask Leaf}
    (missing : table p = none) : Extends table (AddSupport table p) := by
  intro q a hq
  have hne : q ≠ p := by
    rintro rfl
    simp [missing] at hq
  exact ⟨a, by simpa [AddSupport, hne] using hq, Subset.rfl⟩

private theorem extends_addSupport_of_present {small large : MaskTable Leaf}
    (h : Extends small large) (valid : Anchored large)
    {p : PairMask Leaf} {b : Finset Leaf} (hp : large p = some b) :
    Extends (AddSupport small p) large := by
  intro q a hq
  by_cases he : q = p
  · subst q
    simp [AddSupport] at hq
    exact ⟨b, hp, hq ▸ valid p b hp⟩
  · exact h q a (by simpa [AddSupport, he] using hq)

theorem missing_support_invisible_iff {table : MaskTable Leaf} {p : PairMask Leaf}
    (missing : table p = none) :
    (∀ q r, Sparse (AddSupport table p) q r ↔ Sparse table q r) ↔
      ∀ q b, table q = some b → (p.val ∩ q.val).card = 1 → ¬ p.val ⊆ b := by
  constructor
  · intro h q b hq hover hsub
    have hne : q ≠ p := by
      rintro rfl
      simp [missing] at hq
    have hs : Sparse (AddSupport table p) p q :=
      ⟨hover, p.val, b, by simp [AddSupport], by simpa [AddSupport, hne] using hq, hsub⟩
    obtain ⟨_, a, _, ha, _, _⟩ := (h p q).mp hs
    simp [missing] at ha
  · intro h q r
    refine ⟨?_, sparse_of_extends (addSupport_extends missing)⟩
    rintro ⟨hoverlap, a, b, hq, hr, hsub⟩
    by_cases he : r = p
    · subst r
      have hb : p.val = b := by simpa [AddSupport] using hr
      have hqp : q = p := pair_eq_of_subset (hb ▸ hsub)
      subst q
      simp [p.property] at hoverlap
    · have hr' : table r = some b := by simpa [AddSupport, he] using hr
      by_cases hq' : q = p
      · subst q
        exact (h r b hr' hoverlap hsub).elim
      · exact ⟨hoverlap, a, b, by simpa [AddSupport, hq'] using hq, hr', hsub⟩

theorem same_support_and_masks_fix_cluster_family (first second : MaskTable Leaf)
    (same : SameSupport first second)
    (sameMask : ∀ p a b, first p = some a → second p = some b → a = b) :
    ClusterFamily first = ClusterFamily second := by
  ext mask
  constructor
  · rintro (h | ⟨p, hp⟩)
    · exact Or.inl h
    · obtain ⟨b, hb⟩ := (same p).mp ⟨mask, hp⟩
      exact Or.inr ⟨p, (sameMask p mask b hp hb).symm ▸ hb⟩
  · rintro (h | ⟨p, hp⟩)
    · exact Or.inl h
    · obtain ⟨a, ha⟩ := (same p).mpr ⟨mask, hp⟩
      exact Or.inr ⟨p, sameMask p a mask ha hp ▸ ha⟩

section Uniqueness

variable [Fintype Leaf]

private theorem expand_extends (table : MaskTable Leaf) (p : PairMask Leaf) (x : Leaf) :
    Extends table (Expand table p x) :=
  fun _ _ hq => ⟨_, expand_row hq, seed_subset_closeWith _ _⟩

private theorem extends_expand_of_membership {small large : MaskTable Leaf}
    (h : Extends small large) (valid : Closed large)
    {p : PairMask Leaf} {b : Finset Leaf} {x : Leaf}
    (hp : large p = some b) (hx : x ∈ b) : Extends (Expand small p x) large := by
  intro q a hq
  cases hrow : small q with
  | none => simp [Expand, hrow] at hq
  | some old =>
    obtain ⟨target, ht, hsub⟩ := h q old hrow
    have heq : CloseWith (Enable small p x) old = a :=
      Option.some.inj ((expand_row hrow).symm.trans hq)
    refine ⟨target, ht, heq ▸ closeWith_least hsub ⟨?_, ?_⟩⟩
    · intro r mask hr hanchor
      obtain ⟨rlarge, hlarge, hrsub⟩ := h r mask hr
      exact hrsub.trans (valid.2 q target ht r rlarge hlarge hanchor)
    · intro hanchor
      exact valid.2 q target ht p b hp hanchor hx

private theorem expansion_removes_original {table : MaskTable Leaf}
    (valid : Closed table) {p : PairMask Leaf} {a : Finset Leaf} {x : Leaf}
    (row : table p = some a) (fresh : x ∉ a) :
    a ∉ ClusterFamily (Expand table p x) := by
  have hsize : 2 ≤ a.card := by simpa [p.property] using card_le_card (valid.1 p a row)
  apply new_leaf_removes_old_cluster (table := table) (expanded := Expand table p x) hsize fresh
  · intro q
    cases h : table q <;> simp [h, Expand]
  · intro q hq he
    have hcontains := (closeWith_enable table p x a).2
      ((valid.1 p a row).trans (seed_subset_closeWith _ _))
    exact fresh (Option.some.inj ((expand_row hq).symm.trans he) ▸ hcontains)
  · intro q old new hq hnew hne
    have he : CloseWith (Enable table p x) old = new :=
      Option.some.inj ((expand_row hq).symm.trans hnew)
    rw [← he]
    exact changed_mask_contains_new_leaf table p x (valid.2 q old hq) (he ▸ Ne.symm hne)

/-- On an exact sparse fibre, each feasible single change witnesses a distinct cluster family. -/
theorem exact_sparse_uniqueness_criterion
    (view : PairMask Leaf → PairMask Leaf → Prop) (least : MaskTable Leaf)
    (leastValid : ExactView view least)
    (forced : ∀ other, ExactView view other → Extends least other) :
    (∀ other, ExactView view other → ClusterFamily other = ClusterFamily least) ↔
      (∀ p, least p = none → ¬ ExactView view (AddSupport least p)) ∧
      (∀ p a x, least p = some a → x ∉ a → ¬ ExactView view (Expand least p x)) := by
  classical
  constructor
  · intro hall
    constructor
    · intro p hmissing hexact
      have hnew : p.val ∈ ClusterFamily (AddSupport least p) :=
        Or.inr ⟨p, by simp [AddSupport]⟩
      rw [hall _ hexact] at hnew
      exact unsupported_pair_mask_is_new leastValid.1.1 hmissing hnew
    · intro p a x hrow hfresh hexact
      have hgone := expansion_removes_original leastValid.1 hrow hfresh
      rw [hall _ hexact] at hgone
      exact hgone (Or.inr ⟨p, hrow⟩)
  · rintro ⟨nosupport, nomembership⟩ other hexact
    have hb := forced other hexact
    symm
    apply same_support_and_masks_fix_cluster_family
    · intro p
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, h, _⟩ := hb p a ha
        exact ⟨b, h⟩
      · rintro ⟨b, hp⟩
        cases h : least p with
        | some a => exact ⟨a, rfl⟩
        | none =>
          exact False.elim (nosupport p h (exact_between leastValid hexact
            (addSupport_closed (p := p) leastValid.1) (addSupport_extends h)
            (extends_addSupport_of_present hb hexact.1.1 hp)))
    · intro p a b ha hp
      obtain ⟨b', hb', hab'⟩ := hb p a ha
      have he : b' = b := Option.some.inj (hb'.symm.trans hp)
      subst b'
      apply Subset.antisymm hab'
      intro x hx
      by_contra hfresh
      exact nomembership p a x ha hfresh (exact_between leastValid hexact
        (expand_closed leastValid.1 p x) (expand_extends least p x)
        (extends_expand_of_membership hb hexact.1 hp hx))

private theorem mem_seedRow {view : PairMask Leaf → PairMask Leaf → Prop}
    {q : PairMask Leaf} {x : Leaf} :
    x ∈ seedRow view q ↔ x ∈ q.val ∨ ∃ p, view p q ∧ x ∈ p.val := by
  classical
  simp [seedRow]

private theorem seedTable_of_observed {view : PairMask Leaf → PairMask Leaf → Prop}
    {q : PairMask Leaf} (hq : Observed view q) :
    seedTable view q = some (seedRow view q) := by
  simp [seedTable, hq]

private theorem leastTable_row {view : PairMask Leaf → PairMask Leaf → Prop}
    {q : PairMask Leaf} (hq : Observed view q) :
    leastTable view q = some (CloseWith (Obeys (seedTable view)) (seedRow view q)) := by
  simp [leastTable, seedTable_of_observed hq]

private theorem leastTable_row_spec {view : PairMask Leaf → PairMask Leaf → Prop}
    {q : PairMask Leaf} {a : Finset Leaf} (h : leastTable view q = some a) :
    Observed view q ∧ a = CloseWith (Obeys (seedTable view)) (seedRow view q) := by
  classical
  by_cases hobs : Observed view q
  · exact ⟨hobs, (Option.some.inj ((leastTable_row hobs).symm.trans h)).symm⟩
  · simp [leastTable, seedTable, hobs] at h

theorem leastTable_closed (view : PairMask Leaf → PairMask Leaf → Prop) :
    Closed (leastTable view) := by
  constructor
  · intro q a ha x hx
    obtain ⟨_, rfl⟩ := leastTable_row_spec ha
    exact seed_subset_closeWith _ _ (mem_seedRow.mpr (Or.inl hx))
  · intro q b hb p a ha hanchor
    obtain ⟨_, rfl⟩ := leastTable_row_spec hb
    obtain ⟨hobs, rfl⟩ := leastTable_row_spec ha
    have hclosed : Obeys (seedTable view) (CloseWith (Obeys (seedTable view)) (seedRow view q)) :=
      closeWith_obeys (fun _ h => h) _
    exact least_horn_mask _ (hclosed p _ (seedTable_of_observed hobs) hanchor) hclosed

omit [Fintype Leaf] in
private theorem observed_defined {view : PairMask Leaf → PairMask Leaf → Prop}
    {table : MaskTable Leaf} (exactView : ExactView view table) {q : PairMask Leaf}
    (h : Observed view q) : ∃ a, table q = some a := by
  obtain ⟨p, h | h⟩ := h
  · obtain ⟨_, _, b, _, hb, _⟩ := (exactView.2 p q).mpr h
    exact ⟨b, hb⟩
  · obtain ⟨_, a, _, ha, _, _⟩ := (exactView.2 q p).mpr h
    exact ⟨a, ha⟩

private theorem seed_subset_of_exact {view : PairMask Leaf → PairMask Leaf → Prop}
    {table : MaskTable Leaf} (exactView : ExactView view table)
    {q : PairMask Leaf} {a : Finset Leaf} (hq : table q = some a) :
    seedRow view q ⊆ a := by
  intro x hx
  obtain hx | ⟨p, hp, hx⟩ := mem_seedRow.mp hx
  · exact exactView.1.1 q a hq hx
  · exact sparse_observation_forces_mask_containment ((exactView.2 p q).mpr hp) a hq hx

theorem leastTable_forced {view : PairMask Leaf → PairMask Leaf → Prop} {table : MaskTable Leaf}
    (h : ExactView view table) : Extends (leastTable view) table := by
  classical
  intro q row hq
  obtain ⟨hobs, rfl⟩ := leastTable_row_spec hq
  obtain ⟨a, ha⟩ := observed_defined h hobs
  refine ⟨a, ha, least_horn_mask _ (seed_subset_of_exact h ha) ?_⟩
  intro p seed hseed hanchor
  by_cases hp : Observed view p
  · have he : seedRow view p = seed :=
      Option.some.inj ((seedTable_of_observed hp).symm.trans hseed)
    obtain ⟨b, hb⟩ := observed_defined h hp
    exact he ▸ (seed_subset_of_exact h hb).trans (h.1.2 q a ha p b hb hanchor)
  · simp [seedTable, hp] at hseed

/-- Failure of the least table to realize the exact view certifies inconsistency. -/
theorem leastTable_exact_of_exists {view : PairMask Leaf → PairMask Leaf → Prop}
    {table : MaskTable Leaf} (h : ExactView view table) : ExactView view (leastTable view) := by
  refine ⟨leastTable_closed view, fun p q => ⟨?_, ?_⟩⟩
  · intro hs
    exact (h.2 p q).mp (sparse_of_extends (leastTable_forced h) hs)
  · intro hpq
    have hp : Observed view p := ⟨q, Or.inr hpq⟩
    have hq : Observed view q := ⟨p, Or.inl hpq⟩
    exact ⟨((h.2 p q).mpr hpq).1, _, _, leastTable_row hp, leastTable_row hq,
      fun _ hx => seed_subset_closeWith _ _ (mem_seedRow.mpr (Or.inr ⟨p, hpq, hx⟩))⟩

/-- The single-change criterion applies to the least table constructed from the view alone. -/
theorem least_table_uniqueness (view : PairMask Leaf → PairMask Leaf → Prop)
    (consistent : ∃ table, ExactView view table) :
    (∀ other, ExactView view other → ClusterFamily other = ClusterFamily (leastTable view)) ↔
      (∀ p, leastTable view p = none → ¬ ExactView view (AddSupport (leastTable view) p)) ∧
      (∀ p a x, leastTable view p = some a → x ∉ a →
        ¬ ExactView view (Expand (leastTable view) p x)) := by
  obtain ⟨_, witness⟩ := consistent
  exact exact_sparse_uniqueness_criterion view (leastTable view)
    (leastTable_exact_of_exists witness) (fun _ h => leastTable_forced h)

/-- Feasibility of adding a support row decides whether that pair can be defined. -/
theorem support_possible (view : PairMask Leaf → PairMask Leaf → Prop)
    (p : PairMask Leaf) (missing : leastTable view p = none) :
    ExactView view (AddSupport (leastTable view) p) ↔
      ∃ other a, ExactView view other ∧ other p = some a := by
  constructor
  · intro h
    exact ⟨_, p.val, h, by simp [AddSupport]⟩
  · rintro ⟨other, a, ho, hp⟩
    exact exact_between (leastTable_exact_of_exists ho) ho
      (addSupport_closed (p := p) (leastTable_closed view)) (addSupport_extends missing)
      (extends_addSupport_of_present (leastTable_forced ho) ho.1.1 hp)

/-- Any collection of individually feasible support additions is jointly realizable. -/
theorem jointly_possible (view : PairMask Leaf → PairMask Leaf → Prop)
    (hc : ExactView view (leastTable view)) (ps : Finset (PairMask Leaf))
    (fresh : ∀ p ∈ ps, leastTable view p = none) :
    ExactView view (addPairs (leastTable view) ps) ↔
      ∀ p ∈ ps, ExactView view (AddSupport (leastTable view) p) := by
  constructor
  · intro h p hp
    exact (support_possible view p (fresh p hp)).mpr
      ⟨_,p.val,h,by simp [addPairs,hp]⟩
  · intro h
    induction ps using Finset.induction_on with
    | empty =>
      have e : addPairs (leastTable view) ∅ = leastTable view := by
        funext p
        simp [addPairs]
      rwa [e]
    | @insert p ps hp ih =>
      have old := ih (fun q hq => fresh q (mem_insert_of_mem hq))
        (fun q hq => h q (mem_insert_of_mem hq))
      let t := addPairs (leastTable view) ps
      have missing : t p = none := by
        simp [t, addPairs,hp,fresh p (mem_insert_self p ps)]
      have next : addPairs (leastTable view) (insert p ps) = AddSupport t p := by
        funext q
        by_cases he : q = p <;> simp [AddSupport,t,addPairs,he]
      rw [next]
      refine ⟨addSupport_closed old.1,?_⟩
      have single := h p (mem_insert_self p ps)
      have blocked := (missing_support_invisible_iff (fresh p (mem_insert_self p ps))).mp
        (fun q r => (single.2 q r).trans (hc.2 q r).symm)
      have clear : ∀ q b, t q = some b → (p.val ∩ q.val).card = 1 → ¬ p.val ⊆ b := by
        intro q b hq hmeet hs
        by_cases ha : q ∈ ps
        · have e : q.val = b := by simpa [t,addPairs,ha] using hq
          have ep : p = q := pair_eq_of_subset (hs.trans (ge_of_eq e))
          exact hp (ep.symm ▸ ha)
        · exact blocked q b (by simpa [t, addPairs,ha] using hq) hmeet hs
      exact fun q r => ((missing_support_invisible_iff missing).mpr clear q r).trans (old.2 q r)

theorem support_families (view : PairMask Leaf → PairMask Leaf → Prop)
    (ps qs : Finset (PairMask Leaf))
    (hp : ∀ p ∈ ps, leastTable view p = none)
    (hq : ∀ q ∈ qs, leastTable view q = none)
    (vp : ExactView view (addPairs (leastTable view) ps))
    (vq : ExactView view (addPairs (leastTable view) qs)) :
    ClusterFamily (addPairs (leastTable view) ps) =
      ClusterFamily (addPairs (leastTable view) qs) ↔ ps = qs := by
  have key (s : Finset (PairMask Leaf)) (hs : ExactView view (addPairs (leastTable view) s))
      (p : PairMask Leaf) (h : leastTable view p = none) :
      p.val ∈ ClusterFamily (addPairs (leastTable view) s) ↔ p ∈ s := by
    constructor
    · intro hmem
      by_contra hout
      exact unsupported_pair_mask_is_new hs.1.1 (p := p) (by simp [addPairs,hout,h]) hmem
    · intro hin
      exact Or.inr ⟨p,by simp [addPairs,hin]⟩
  constructor
  · intro e
    ext p
    constructor
    · intro h
      rw [← key qs vq p (hp p h), ← e]
      exact (key ps vp p (hp p h)).mpr h
    · intro h
      rw [← key ps vp p (hq p h),e]
      exact (key qs vq p (hq p h)).mpr h
  · rintro rfl
    rfl

/-- Testing one leaf in a forced row decides whether it occurs in any exact realization. -/
theorem membership_possible (view : PairMask Leaf → PairMask Leaf → Prop)
    (p : PairMask Leaf) (a : Finset Leaf) (ha : leastTable view p = some a) (x : Leaf) :
    ExactView view (Expand (leastTable view) p x) ↔
      ∃ other b, ExactView view other ∧ other p = some b ∧ x ∈ b := by
  constructor
  · intro h
    exact ⟨_, _, h, expand_row ha, (closeWith_enable (leastTable view) p x a).2
      (((leastTable_closed view).1 p a ha).trans (seed_subset_closeWith _ _))⟩
  · rintro ⟨other,b,ho,hp,hx⟩
    exact exact_between (leastTable_exact_of_exists ho) ho
      (expand_closed (leastTable_closed view) p x) (expand_extends (leastTable view) p x)
      (extends_expand_of_membership (leastTable_forced ho) ho.1 hp hx)

theorem no_change_forces_table (view : PairMask Leaf → PairMask Leaf → Prop)
    (h : NoChange view) (other : MaskTable Leaf) (ho : ExactView view other) :
    other = leastTable view := by
  funext p
  cases hp : leastTable view p with
  | none =>
    cases he : other p with
    | none => rfl
    | some a =>
      exact (h.1 p hp ((support_possible view p hp).mpr ⟨_, _, ho, he⟩)).elim
  | some a =>
    obtain ⟨b,hb,hab⟩ := leastTable_forced ho p a hp
    have hba : b ⊆ a := by
      intro x hx
      by_contra hfresh
      exact h.2 p a x hp hfresh ((membership_possible view p a hp x).mpr ⟨_,_,ho,hb,hx⟩)
    rwa [Subset.antisymm hab hba]

end Uniqueness

end Regularization
