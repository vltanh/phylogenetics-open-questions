module

public import Mathlib

open scoped BigOperators

namespace TraceIndicesChallenge

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

structure ParentTree (n : ℕ) where
  parent : Fin n → Option (Fin n)
  earlier : ∀ child p, parent child = some p → p.val < child.val
  uniqueRoot : ∀ v, parent v = none ↔ v.val = 0

def adjacent {n : ℕ} (t : ParentTree n) (u v : Fin n) : Prop :=
  t.parent u = some v ∨ t.parent v = some u

def tip {n : ℕ} (t : ParentTree n) (u : Fin n) : Prop :=
  (Finset.univ.filter (adjacent t u)).card = 1

abbrev Position {n : ℕ} (length : Fin n → ℕ) := Σ v, Fin (length v)

structure EdgeMatching {n : ℕ} (t : ParentTree n) (length : Fin n → ℕ) where
  pair : Position length → Position length → Prop
  symmetric : ∀ ⦃p q⦄, pair p q → pair q p
  joinsEdge : ∀ p q, pair p q → adjacent t p.1 q.1
  uniquePartner : ∀ p q r, pair p q → pair p r → q.1 = r.1 → q = r
  inOrder : ∀ p₁ p₂ q₁ q₂, pair p₁ q₁ → pair p₂ q₂ →
    p₁.1 = p₂.1 → q₁.1 = q₂.1 → p₁.2.val < p₂.2.val → q₁.2.val < q₂.2.val

private def parentMatch {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (p q : Position length) : Prop :=
  h.pair p q ∧ t.parent p.1 = some q.1

private theorem matchingParent_unique {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    {h : EdgeMatching t length} {p q r : Position length}
    (hpq : parentMatch h p q) (hpr : parentMatch h p r) : q = r :=
  h.uniquePartner p q r hpq.1 hpr.1 (Option.some.inj (hpq.2.symm.trans hpr.2))

private def traceRoot {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (p : Position length) : Position length :=
  if parent : ∃ q, parentMatch h p q then traceRoot h (Classical.choose parent) else p
termination_by p.1.val
decreasing_by exact t.earlier _ _ (Classical.choose_spec parent).2

private theorem traceRoot_step {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    {h : EdgeMatching t length} {p q : Position length} (hpq : parentMatch h p q) :
    traceRoot h p = traceRoot h q := by
  conv_lhs => rw [traceRoot, dite_eq_left ⟨q, hpq⟩]
  exact congrArg (traceRoot h) (matchingParent_unique (Classical.choose_spec ⟨q, hpq⟩) hpq)

private theorem traceRoot_self {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    {h : EdgeMatching t length} {p : Position length} (hn : ¬ ∃ q, parentMatch h p q) :
    traceRoot h p = p := by
  rw [traceRoot, dite_eq_right hn]

private theorem traceRoot_le {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (p : Position length) : (traceRoot h p).1.val ≤ p.1.val := by
  by_cases parent : ∃ q, parentMatch h p q
  · obtain ⟨q, hq⟩ := parent
    rw [traceRoot_step hq]
    exact (traceRoot_le h q).trans (t.earlier _ _ hq.2).le
  · rw [traceRoot_self parent]
termination_by p.1.val
decreasing_by exact t.earlier _ _ hq.2

private theorem sameVertex_sameRoot {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (p q : Position length) (sameVertex : p.1 = q.1)
    (hroot : traceRoot h p = traceRoot h q) : p = q := by
  by_cases parentP : ∃ u, parentMatch h p u
  · obtain ⟨u, hu⟩ := parentP
    by_cases parentQ : ∃ v, parentMatch h q v
    · obtain ⟨v, hv⟩ := parentQ
      have sameParent : u.1 = v.1 := Option.some.inj (hu.2.symm.trans (sameVertex ▸ hv.2))
      have rootsParent : traceRoot h u = traceRoot h v :=
        (traceRoot_step hu).symm.trans (hroot.trans (traceRoot_step hv))
      have hpv : u = v := sameVertex_sameRoot h u v sameParent rootsParent
      subst v
      exact h.uniquePartner u p q (h.symmetric hu.1) (h.symmetric hv.1) sameVertex
    · rw [traceRoot_step hu, traceRoot_self parentQ] at hroot
      have hle := traceRoot_le h u
      rw [hroot, ← sameVertex] at hle
      exact False.elim (not_lt_of_ge hle (t.earlier _ _ hu.2))
  · by_cases parentQ : ∃ v, parentMatch h q v
    · obtain ⟨v, hv⟩ := parentQ
      rw [traceRoot_self parentP, traceRoot_step hv] at hroot
      have hle := traceRoot_le h v
      rw [← hroot, sameVertex] at hle
      exact False.elim (not_lt_of_ge hle (t.earlier _ _ hv.2))
    · simpa only [traceRoot_self parentP, traceRoot_self parentQ] using hroot
termination_by p.1.val
decreasing_by exact t.earlier _ _ hu.2

private theorem traceRoot_eq_of_reachable {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) {p q : Position length}
    (connected : Relation.ReflTransGen h.pair p q) : traceRoot h p = traceRoot h q := by
  induction connected with
  | refl => rfl
  | tail _ edge ih =>
    rcases h.joinsEdge _ _ edge with hpq | hqp
    · exact ih.trans (traceRoot_step ⟨edge, hpq⟩)
    · exact ih.trans (traceRoot_step ⟨h.symmetric edge, hqp⟩).symm

theorem one_position_per_vertex {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (p q : Position length)
    (connected : Relation.ReflTransGen h.pair p q) (sameVertex : p.1 = q.1) :
    p = q := by
  exact sameVertex_sameRoot h p q sameVertex (traceRoot_eq_of_reachable h connected)

private theorem matched_when_adjacent {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) {p q : Position length}
    (connected : Relation.ReflTransGen h.pair p q)
    (parent : t.parent p.1 = some q.1) : h.pair p q := by
  have eqRoot := traceRoot_eq_of_reachable h connected
  by_cases matchParent : ∃ r, parentMatch h p r
  · obtain ⟨r, hr⟩ := matchParent
    have sameVertex := Option.some.inj (hr.2.symm.trans parent)
    rw [traceRoot_step hr] at eqRoot
    have eq := sameVertex_sameRoot h r q sameVertex eqRoot
    exact eq ▸ hr.1
  · rw [traceRoot_self matchParent] at eqRoot
    have le := traceRoot_le h q
    rw [← eqRoot] at le
    exact False.elim (not_lt_of_ge le (t.earlier _ _ parent))

def componentOf {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} (h : EdgeMatching t length)
    (p : Position length) : Finset (Position length) :=
  Finset.univ.filter fun q => Relation.ReflTransGen h.pair p q

def groups {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} (h : EdgeMatching t length) :
    Finset (Finset (Position length)) :=
  Finset.univ.image fun p => Finset.univ.filter fun q => Relation.ReflTransGen h.pair p q

def componentColumn {n : ℕ} {length : Fin n → ℕ} {α : Type}
    (label : Position length → α) (component : Finset (Position length)) (v : Fin n) : Option α :=
  if existsHere : ∃ p, p ∈ component ∧ p.1 = v
  then some (label (Classical.choose existsHere))
  else none

def actualCost {n : ℕ} {α : Type} (t : ParentTree n)
    (c : α → α → ℝ) (col : Fin n → α) : ℝ :=
  ∑ v : Fin n, (t.parent v).elim 0 (fun p => c (col p) (col v))

def partnerSymbol {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} {α : Type}
    (h : EdgeMatching t length) (label : Position length → α)
    (v : Fin n) (p : Position length) : Option α :=
  if partner : ∃ q, h.pair p q ∧ q.1 = v
  then some (label (Classical.choose partner))
  else none

def edgeReplay {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} {α : Type}
    (h : EdgeMatching t length) (label : Position length → α)
    (c : Option α → Option α → ℝ) (u v : Fin n) : ℝ :=
  (∑ i : Fin (length u), c (some (label ⟨u, i⟩)) (partnerSymbol h label v ⟨u, i⟩)) +
    ∑ j : Fin (length v),
      if partnerSymbol h label u ⟨v, j⟩ = none then c none (some (label ⟨v, j⟩)) else 0

private def hasVertex {n : ℕ} {length : Fin n → ℕ} (v : Fin n)
    (component : Finset (Position length)) : Prop :=
  ∃ p ∈ component, p.1 = v

private theorem mem_componentOf {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    {h : EdgeMatching t length} {p q : Position length} :
    q ∈ componentOf h p ↔ Relation.ReflTransGen h.pair p q := by
  simp [componentOf]

private theorem componentOf_mem_groups {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (p : Position length) : componentOf h p ∈ groups h := by
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

private theorem connected_reverse {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    {h : EdgeMatching t length} {p q : Position length}
    (conn : Relation.ReflTransGen h.pair p q) : Relation.ReflTransGen h.pair q p := by
  induction conn with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (h.symmetric edge)).trans ih

private theorem componentOf_eq_of_connected {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    {h : EdgeMatching t length} {p q : Position length}
    (conn : Relation.ReflTransGen h.pair p q) : componentOf h p = componentOf h q := by
  ext r
  simp only [mem_componentOf]
  exact ⟨fun c => (connected_reverse conn).trans c, fun c => conn.trans c⟩

private theorem componentOf_eq_of_mem {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    {h : EdgeMatching t length} {component : Finset (Position length)}
    (hcomp : component ∈ groups h) {p : Position length} (hp : p ∈ component) :
    componentOf h p = component := by
  change component ∈ Finset.univ.image (componentOf h) at hcomp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hcomp
  exact componentOf_eq_of_connected (connected_reverse (mem_componentOf.mp hp))

private theorem column_eq_at_mem {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} {α : Type}
    {h : EdgeMatching t length} (label : Position length → α)
    {component : Finset (Position length)} (hcomp : component ∈ groups h)
    {p : Position length} (hp : p ∈ component) :
    componentColumn label component p.1 = some (label p) := by
  have he : ∃ q ∈ component, q.1 = p.1 := ⟨p, hp, rfl⟩
  unfold componentColumn
  rw [dite_eq_left he]
  have close := Classical.choose_spec he
  have hc : Classical.choose he ∈ componentOf h p :=
    (componentOf_eq_of_mem hcomp hp).symm ▸ close.1
  have h := one_position_per_vertex h p (Classical.choose he) (mem_componentOf.mp hc) close.2.symm
  exact congrArg (fun q => some (label q)) h.symm

private theorem column_eq_none {n : ℕ} {length : Fin n → ℕ} {α : Type}
    (label : Position length → α) (component : Finset (Position length)) (v : Fin n)
    (absent : ¬ hasVertex v component) : componentColumn label component v = none := by
  have he : ¬ ∃ q ∈ component, q.1 = v := absent
  unfold componentColumn
  exact dite_eq_right he

private theorem partner_eq_column {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} {α : Type}
    (h : EdgeMatching t length) (label : Position length → α) (p : Position length)
    (v : Fin n) (adj : adjacent t p.1 v) :
    partnerSymbol h label v p = componentColumn label (componentOf h p) v := by
  by_cases hp : ∃ q, h.pair p q ∧ q.1 = v
  · have found := Classical.choose_spec hp
    have he : Classical.choose hp ∈ componentOf h p := mem_componentOf.mpr (.single found.1)
    have eq := column_eq_at_mem label (componentOf_mem_groups h p) he
    unfold partnerSymbol
    rw [dite_eq_left hp]
    exact eq.symm.trans (congrArg (componentColumn label (componentOf h p)) found.2)
  · have absent : ¬ hasVertex v (componentOf h p) := by
      rintro ⟨q, hq, hvertex⟩
      have conn := mem_componentOf.mp hq
      have pair : h.pair p q := by
        rcases adj with upper | lower
        · exact matched_when_adjacent h conn (hvertex ▸ upper)
        · exact h.symmetric (matched_when_adjacent h (connected_reverse conn) (hvertex ▸ lower))
      exact hp ⟨q, pair, hvertex⟩
    unfold partnerSymbol
    rw [dite_eq_right hp, column_eq_none label _ v absent]

private theorem componentSum_at_vertex {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (v : Fin n) (f : Finset (Position length) → ℝ) :
    (∑ i : Fin (length v), f (componentOf h ⟨v, i⟩)) =
      ∑ c ∈ (groups h).filter (hasVertex v), f c := by
  refine Finset.sum_bij (fun i _ => componentOf h ⟨v, i⟩) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨componentOf_mem_groups h _, ⟨⟨v, i⟩, mem_componentOf.mpr .refl, rfl⟩⟩
  · intro i _ j _ eq
    have hj : (⟨v, j⟩ : Position length) ∈ componentOf h ⟨v, i⟩ := by
      rw [eq]
      exact mem_componentOf.mpr .refl
    have hpos := one_position_per_vertex h ⟨v, i⟩ ⟨v, j⟩ (mem_componentOf.mp hj) rfl
    exact eq_of_heq (Sigma.mk.inj hpos).2
  · intro c hc
    obtain ⟨hcomp, ⟨⟨u, i⟩, hi, hvertex⟩⟩ := Finset.mem_filter.mp hc
    change u = v at hvertex
    subst u
    exact ⟨i, Finset.mem_univ _, componentOf_eq_of_mem hcomp hi⟩
  · intro i _
    rfl

private theorem edgeReplay_components {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} {α : Type}
    (h : EdgeMatching t length) (label : Position length → α) (c : Option α → Option α → ℝ)
    (hgap : c none none = 0) (u v : Fin n) (parent : t.parent v = some u) :
    edgeReplay h label c u v =
      ∑ comp ∈ groups h, c (componentColumn label comp u) (componentColumn label comp v) := by
  have comp_self (v : Fin n) (i : Fin (length v)) :
      componentColumn label (componentOf h ⟨v, i⟩) v = some (label ⟨v, i⟩) :=
    column_eq_at_mem label (componentOf_mem_groups h _) (mem_componentOf.mpr .refl)
  let f : Finset (Position length) → ℝ := fun comp =>
    c (componentColumn label comp u) (componentColumn label comp v)
  let g : Finset (Position length) → ℝ := fun comp =>
    if componentColumn label comp u = none then c none (componentColumn label comp v) else 0
  have first : (∑ i : Fin (length u), c (some (label ⟨u, i⟩)) (partnerSymbol h label v ⟨u, i⟩)) =
      ∑ i : Fin (length u), f (componentOf h ⟨u, i⟩) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    rw [comp_self, partner_eq_column h label ⟨u, i⟩ v (Or.inr parent)]
  have second : (∑ j : Fin (length v),
      if partnerSymbol h label u ⟨v, j⟩ = none then c none (some (label ⟨v, j⟩)) else 0) =
      ∑ j : Fin (length v), g (componentOf h ⟨v, j⟩) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [g]
    rw [comp_self, partner_eq_column h label ⟨v, j⟩ u (Or.inl parent)]
  unfold edgeReplay
  rw [first, second, componentSum_at_vertex h u f, componentSum_at_vertex h v g,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro comp comp_in
  change (if hasVertex u comp then f comp else 0) + (if hasVertex v comp then g comp else 0) = f comp
  by_cases hu : hasVertex u comp
  · obtain ⟨p, hp, vertex⟩ := hu
    have symbol : componentColumn label comp u = some (label p) :=
      vertex ▸ column_eq_at_mem label comp_in hp
    rw [ite_eq_left ⟨p, hp, vertex⟩]
    simp [g, symbol]
  · by_cases hv : hasVertex v comp
    · rw [ite_eq_right hu, ite_eq_left hv, zero_add]
      simp [f, g, column_eq_none label comp u hu]
    · rw [ite_eq_right hu, ite_eq_right hv]
      simp [f, column_eq_none label comp u hu, column_eq_none label comp v hv, hgap]

theorem replay_decomposes {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α)
    (c : Option α → Option α → ℝ) (hgap : c none none = 0) :
    (∑ v : Fin n, (t.parent v).elim 0 (fun p => edgeReplay h label c p v)) =
    ∑ component ∈ groups h, actualCost t c (componentColumn label component) := by
  unfold actualCost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  cases parent : t.parent v with
  | none => simp
  | some u => exact edgeReplay_components h label c hgap u v parent

def conditionalCost {n : ℕ} {α : Type} (t : ParentTree n)
    (c : α → α → ℝ) (col : Fin n → α) : ℝ :=
  sInf {value | ∃ choices : Fin n → α, (∀ v, tip t v → choices v = col v) ∧
    value = actualCost t c choices}

def touchesTip {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (comp : Finset (Position length)) : Prop :=
  ∃ p ∈ comp, tip t p.1

def retainedCost {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α) (c : Option α → Option α → ℝ) : ℝ :=
  ∑ comp ∈ (groups h).filter (touchesTip (t := t)),
    conditionalCost t c (componentColumn label comp)

def historyReplay {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α) (c : Option α → Option α → ℝ) : ℝ :=
  ∑ v : Fin n, (t.parent v).elim 0 (fun p => edgeReplay h label c p v)

theorem conditional_le_replay {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α) (c : Option α → Option α → ℝ)
    (hc : ∀ a b, 0 ≤ c a b) (hgap : c none none = 0) :
    retainedCost h label c ≤ historyReplay h label c := by
  have nonneg (col : Fin n → Option α) : 0 ≤ actualCost t c col := by
    unfold actualCost
    apply Finset.sum_nonneg
    intro v _
    cases parent : t.parent v with
    | none => exact le_rfl
    | some u => exact hc _ _
  unfold retainedCost historyReplay
  rw [replay_decomposes h label c hgap]
  calc
    _ ≤ ∑ comp ∈ (groups h).filter (touchesTip (t := t)),
        actualCost t c (componentColumn label comp) := by
      apply Finset.sum_le_sum
      intro comp _
      unfold conditionalCost
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro value ⟨choices, _, rfl⟩
        exact nonneg choices
      · exact ⟨componentColumn label comp, fun _ _ => rfl, rfl⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun comp _ _ => nonneg (componentColumn label comp)

structure Phylogeny (k : ℕ) where
  n : ℕ
  topology : ParentTree n
  place : Fin k → Fin n
  uniqueTip : Function.Injective place
  allTips : ∀ v, tip topology v ↔ ∃ leaf, place leaf = v

def taxonScore {k : ℕ} {α : Type} (c : α → α → ℝ) (a : Fin k → α)
    (t : Phylogeny k) : ℝ :=
  sInf {value | ∃ f : Fin t.n → α, (∀ i, f (t.place i) = a i) ∧
    value = actualCost t.topology c f}

def validMetric {α : Type} (c : α → α → ℝ) : Prop :=
  (∀ x, c x x = 0) ∧ (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧
    ∀ x y z, c x z ≤ c x y + c y z

private def starParent (k : ℕ) : ParentTree (k+1) where
  parent := Fin.cases none (fun _ => some 0)
  earlier := by
    intro child p h
    cases child using Fin.cases with
    | zero => simp at h
    | succ i =>
      have : p = 0 := Option.some.inj h.symm
      simp [this]
  uniqueRoot := by
    intro v
    cases v using Fin.cases with
    | zero => simp
    | succ i => simp

private theorem star_root_adjacent (k : ℕ) (v : Fin (k+1)) :
    adjacent (starParent k) 0 v ↔ v ≠ 0 := by
  cases v using Fin.cases with
  | zero => simp [adjacent, starParent]
  | succ v => simp [adjacent, starParent]

private theorem star_leaf_adjacent {k : ℕ} (i : Fin k) (v : Fin (k+1)) :
    adjacent (starParent k) i.succ v ↔ v = 0 := by
  cases v using Fin.cases with
  | zero => simp [adjacent, starParent]
  | succ v => simp [adjacent, starParent, Ne.symm (Fin.succ_ne_zero v), Ne.symm (Fin.succ_ne_zero i)]

private def starPhylogeny (k : ℕ) (hk : 3 ≤ k) : Phylogeny k where
  n := k+1
  topology := starParent k
  place := Fin.succ
  uniqueTip := Fin.succ_injective _
  allTips := by
    intro v
    cases v using Fin.cases with
    | zero =>
      have filtered : (Finset.univ.filter (adjacent (starParent k) 0)) =
          (Finset.univ : Finset (Fin (k+1))).erase 0 := by
        ext v
        simp [star_root_adjacent]
      have size : ((Finset.univ : Finset (Fin (k+1))).erase 0).card = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      unfold tip
      rw [filtered, size]
      simp [show k ≠ 1 by omega]
    | succ i =>
      have filtered : (Finset.univ.filter (adjacent (starParent k) i.succ)) = {0} := by
        ext v
        simp [star_leaf_adjacent]
      unfold tip
      rw [filtered]
      simp

private theorem star_score_eq {k : ℕ} {α : Type} (a : Fin k → α)
    (c : α → α → ℝ) (hk : 3 ≤ k) :
    taxonScore c a (starPhylogeny k hk) =
      sInf {score | ∃ parent : α, score = ∑ i : Fin k, c parent (a i)} := by
  unfold taxonScore
  congr 1
  ext score
  constructor
  · rintro ⟨f, hf, rfl⟩
    change Fin (k+1) → α at f
    refine ⟨f 0, ?_⟩
    change actualCost (starParent k) c f = _
    unfold actualCost
    rw [Fin.sum_univ_succ]
    simp only [starParent, Fin.cases_zero, Fin.cases_succ, Option.elim_none,
      Option.elim_some, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (c (f 0)) (hf i)
  · rintro ⟨parent, rfl⟩
    refine ⟨Fin.cons parent a, fun _ => rfl, ?_⟩
    change _ = actualCost (starParent k) c (Fin.cons parent a)
    unfold actualCost
    rw [Fin.sum_univ_succ]
    simp [starParent]

private def centerExtension {k : ℕ} {α : Type} (a : Fin k → α) (t : Phylogeny k)
    (center : α) (v : Fin t.n) : α :=
  if h : ∃ i, t.place i = v then a (Classical.choose h) else center

private theorem centerExtension_tip {k : ℕ} {α : Type} (a : Fin k → α) (t : Phylogeny k)
    (center : α) (i : Fin k) : centerExtension a t center (t.place i) = a i := by
  let ext : ∃ j, t.place j = t.place i := ⟨i, rfl⟩
  rw [centerExtension, dite_eq_left ext]
  exact congrArg a (t.uniqueTip (Classical.choose_spec ext))

private theorem parent_option_cost {n : ℕ} {α : Type} (t : ParentTree n)
    (c : α → α → ℝ) (f : Fin n → α) (v : Fin n) :
    (t.parent v).elim 0 (fun p => c (f p) (f v)) =
      ∑ u, if t.parent v = some u then c (f u) (f v) else 0 := by
  classical
  cases hv : t.parent v with
  | none => simp
  | some u => simp [Finset.sum_ite_eq]

private theorem sum_incident_tip_charges {n : ℕ} (t : ParentTree n) (q : Fin n → ℝ)
    (q0 : ∀ v, ¬ tip t v → q v = 0) :
    (∑ v, (t.parent v).elim 0 (fun u => q u + q v)) = ∑ v, q v := by
  let A (v u : Fin n) := if t.parent u = some v then q v else 0
  let B (v u : Fin n) := if t.parent v = some u then q v else 0
  have part (v : Fin n) :
      (t.parent v).elim 0 (fun u => q u + q v) =
        (∑ u, A u v) + ∑ u, B v u := by
    have expand := parent_option_cost t (fun p z => q p + q z) id v
    change (t.parent v).elim 0 (fun p => q p + q v) =
      ∑ u, if t.parent v = some u then q u + q v else 0 at expand
    rw [expand]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases edge : t.parent v = some u <;> simp [A, B, edge]
  have rotate : (∑ v : Fin n, ∑ u : Fin n, A u v) = ∑ v : Fin n, ∑ u : Fin n, A v u :=
    Finset.sum_comm
  calc
    _ = ∑ v, ((∑ u, A u v) + ∑ u, B v u) := Finset.sum_congr rfl (fun v _ => part v)
    _ = ∑ v, ((∑ u, A v u) + ∑ u, B v u) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, rotate]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_add_distrib]
      have pair (u : Fin n) : A v u + B v u = if adjacent t v u then q v else 0 := by
        by_cases up : t.parent v = some u
        · have other : t.parent u ≠ some v := by
            intro down
            exact (not_lt_of_ge (t.earlier _ _ up).le) (t.earlier _ _ down)
          simp [A, B, adjacent, up, other]
        · simp [A, B, adjacent, up]
      simp_rw [pair]
      rw [← Finset.sum_filter, Finset.sum_const]
      by_cases vt : tip t v
      · unfold tip at vt
        rw [vt, one_nsmul]
      · rw [q0 v vt, nsmul_zero]

private theorem cost_le_star_center {k : ℕ} {α : Type} (a : Fin k → α) (c : α → α → ℝ)
    (hc : validMetric c) (t : Phylogeny k) (center : α) :
    taxonScore c a t ≤ ∑ i, c center (a i) := by
  let f := centerExtension a t center
  have labels (i : Fin k) : f (t.place i) = a i := centerExtension_tip a t center i
  have allNonneg (g : Fin t.n → α) : 0 ≤ actualCost t.topology c g := by
    unfold actualCost
    apply Finset.sum_nonneg
    intro v _
    cases h : t.topology.parent v with
    | none => simp
    | some u => simpa using hc.2.2.1 (g u) (g v)
  have fscore : taxonScore c a t ≤ actualCost t.topology c f := by
    unfold taxonScore
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨g, _, rfl⟩
      exact allNonneg g
    · exact ⟨f, labels, rfl⟩
  let q (v : Fin t.n) := c center (f v)
  have q0 (v : Fin t.n) (notTip : ¬tip t.topology v) : q v = 0 := by
    have noPlace : ¬∃ i, t.place i = v := fun h => notTip ((t.allTips v).2 h)
    unfold q f centerExtension
    rw [dite_eq_right noPlace]
    exact hc.1 center
  have bound : actualCost t.topology c f ≤ ∑ v,
      (t.topology.parent v).elim 0 (fun u => q u + q v) := by
    unfold actualCost
    apply Finset.sum_le_sum
    intro v _
    cases h : t.topology.parent v with
    | none => exact le_rfl
    | some u =>
      change c (f u) (f v) ≤ c center (f u) + c center (f v)
      rw [hc.2.1 center (f u)]
      exact hc.2.2.2 (f u) center (f v)
  have reindex : (∑ v, q v) = ∑ i, c center (a i) := by
    calc
      _ = ∑ v ∈ (Finset.univ : Finset (Fin k)).image t.place, q v := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ unseen
        apply q0
        intro vt
        obtain ⟨i, hi⟩ := (t.allTips v).1 vt
        exact unseen (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      _ = _ := by
        rw [Finset.sum_image (fun _ _ _ _ h => t.uniqueTip h)]
        simp [q, labels]
  exact fscore.trans (bound.trans ((sum_incident_tip_charges t.topology q q0).trans reindex).le)

theorem maximum_is_star {k : ℕ} {α : Type} [Fintype α]
    (a : Fin k → α) (c : α → α → ℝ) (hk : 3 ≤ k) (hc : validMetric c) :
    sSup {score | ∃ t : Phylogeny k, score = taxonScore c a t} =
      sInf {score | ∃ parent : α, score = ∑ i : Fin k, c parent (a i)} := by
  let S := {score | ∃ t : Phylogeny k, score = taxonScore c a t}
  let T := {score | ∃ parent : α, score = ∑ i : Fin k, c parent (a i)}
  change sSup S = sInf T
  let star := starPhylogeny k hk
  have attained : sInf T ∈ S := ⟨star, (star_score_eq a c hk).symm⟩
  have inhabited : T.Nonempty := by
    let i : Fin k := ⟨0, by omega⟩
    exact ⟨_, a i, rfl⟩
  have bound : sInf T ∈ upperBounds S := by
    intro v hv
    obtain ⟨t, rfl⟩ := hv
    apply le_csInf inhabited
    rintro _ ⟨center, rfl⟩
    exact cost_le_star_center a c hc t center
  exact le_antisymm (csSup_le ⟨_, attained⟩ bound) (le_csSup ⟨_, bound⟩ attained)


def ci (m s : ℝ) : ℝ :=
  if s = 0 then 1 else m / s

def ri (m s g : ℝ) : ℝ :=
  if g = m then 1 else (g - s) / (g - m)

theorem index_range (m s g : ℝ) (hm : 0 ≤ m) (hs : m ≤ s) (hg : s ≤ g) :
    ci m s ∈ Set.Icc 0 1 ∧ ri m s g ∈ Set.Icc 0 1 := by
  constructor
  · by_cases h : s = 0
    · simp [ci, h]
    · have hs' : 0 < s := lt_of_le_of_ne (hm.trans hs) (Ne.symm h)
      simp only [ci, ite_eq_right h, Set.mem_Icc]
      exact ⟨div_nonneg hm hs'.le, (div_le_one hs').2 hs⟩
  · by_cases h : g = m
    · simp [ri, h]
    · have hgm : 0 < g - m := sub_pos.mpr (lt_of_le_of_ne (hs.trans hg) (Ne.symm h))
      simp only [ri, ite_eq_right h, Set.mem_Icc]
      exact ⟨div_nonneg (sub_nonneg.mpr hg) hgm.le, (div_le_one hgm).2 (sub_le_sub_left hs g)⟩

def unitCost (x y : Fin 3) : ℝ :=
  if x = y then 0 else 1

def quartetScore (a : Fin 4 → Fin 3) : ℝ :=
  sInf {score | ∃ u v : Fin 3,
    score = unitCost (a 0) u + unitCost (a 1) u + unitCost u v +
      unitCost (a 2) v + unitCost (a 3) v}

def firstColumns : List (Fin 4 → Fin 3) := [![1,2,1,1], ![0,0,1,2]]

def secondColumns : List (Fin 4 → Fin 3) := [![0,0,1,1], ![1,2,1,2]]

def quartetMinimum (a : Fin 4 → Fin 3) : ℝ :=
  ((Finset.univ.image a).card : ℝ) - 1

def quartetMaximum (a : Fin 4 → Fin 3) : ℝ :=
  sInf {score | ∃ center : Fin 3, score = ∑ i : Fin 4, unitCost center (a i)}

private def unitCount (x y : Fin 3) : ℕ :=
  if x = y then 0 else 1

private theorem cast_unitCount (x y : Fin 3) : (unitCount x y : ℝ) = unitCost x y := by
  by_cases e : x = y <;> simp [unitCount, unitCost, e]

private def quartetCount (a : Fin 4 → Fin 3) (uv : Fin 3 × Fin 3) : ℕ :=
  unitCount (a 0) uv.1 + unitCount (a 1) uv.1 + unitCount uv.1 uv.2 +
    unitCount (a 2) uv.2 + unitCount (a 3) uv.2

private def starCount (a : Fin 4 → Fin 3) (center : Fin 3) : ℕ :=
  ∑ i : Fin 4, unitCount center (a i)

private theorem attained_count {ι : Type} (cost : ι → ℕ) (m : ℕ)
    (lower : ∀ i, m ≤ cost i) (attain : ∃ i, cost i = m) :
    sInf {value : ℝ | ∃ i, value = (cost i : ℝ)} = (m : ℝ) := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := attain
    exact ⟨i, by rw [hi]⟩
  · rintro value ⟨i, rfl⟩
    exact_mod_cast lower i

private theorem quartetScore_eq (a : Fin 4 → Fin 3) (m : ℕ)
    (lower : ∀ uv, m ≤ quartetCount a uv) (attain : ∃ uv, quartetCount a uv = m) :
    quartetScore a = m := by
  unfold quartetScore
  rw [← attained_count (quartetCount a) m lower attain]
  congr 1
  ext value
  simp only [Set.mem_ofPred_eq, Prod.exists, quartetCount, Nat.cast_add, cast_unitCount]

private theorem quartetMaximum_eq (a : Fin 4 → Fin 3) (m : ℕ)
    (lower : ∀ center, m ≤ starCount a center) (attain : ∃ center, starCount a center = m) :
    quartetMaximum a = m := by
  unfold quartetMaximum
  rw [← attained_count (starCount a) m lower attain]
  simp only [starCount, Nat.cast_sum, cast_unitCount]

theorem witness_indices :
    (firstColumns.map quartetMinimum).sum = 3 ∧ (firstColumns.map quartetScore).sum = 3 ∧
    (firstColumns.map quartetMaximum).sum = 3 ∧ (secondColumns.map quartetMinimum).sum = 2 ∧
    (secondColumns.map quartetScore).sum = 3 ∧ (secondColumns.map quartetMaximum).sum = 4 ∧
      ci 3 3 = 1 ∧ ri 3 3 3 = 1 ∧ ci 2 3 = 2 / 3 ∧ ri 2 3 4 = 1 / 2 := by
  have q1 : quartetScore ![1,2,1,1] = 1 := by
    simpa only [Nat.cast_one] using quartetScore_eq ![1,2,1,1] 1 (by decide) (by decide)
  have q2 : quartetScore ![0,0,1,2] = 2 := quartetScore_eq ![0,0,1,2] 2 (by decide) (by decide)
  have q3 : quartetScore ![0,0,1,1] = 1 := by
    simpa only [Nat.cast_one] using quartetScore_eq ![0,0,1,1] 1 (by decide) (by decide)
  have q4 : quartetScore ![1,2,1,2] = 2 := quartetScore_eq ![1,2,1,2] 2 (by decide) (by decide)
  have s1 : quartetMaximum ![1,2,1,1] = 1 := by
    simpa only [Nat.cast_one] using quartetMaximum_eq ![1,2,1,1] 1 (by decide) (by decide)
  have s2 : quartetMaximum ![0,0,1,2] = 2 := quartetMaximum_eq ![0,0,1,2] 2 (by decide) (by decide)
  have s3 : quartetMaximum ![0,0,1,1] = 2 := quartetMaximum_eq ![0,0,1,1] 2 (by decide) (by decide)
  have s4 : quartetMaximum ![1,2,1,2] = 2 := quartetMaximum_eq ![1,2,1,2] 2 (by decide) (by decide)
  have c1 : (Finset.univ.image (![1,2,1,1] : Fin 4 → Fin 3)).card = 2 := by decide
  have c2 : (Finset.univ.image (![0,0,1,2] : Fin 4 → Fin 3)).card = 3 := by decide
  have c3 : (Finset.univ.image (![0,0,1,1] : Fin 4 → Fin 3)).card = 2 := by decide
  have c4 : (Finset.univ.image (![1,2,1,2] : Fin 4 → Fin 3)).card = 2 := by decide
  norm_num [firstColumns, secondColumns, quartetMinimum, c1, c2, c3, c4,
    q1, q2, q3, q4, s1, s2, s3, s4, ci, ri]

end

end TraceIndicesChallenge
