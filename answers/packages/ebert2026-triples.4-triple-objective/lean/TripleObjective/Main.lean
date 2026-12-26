module

public import TripleObjective.Defs

@[expose] public section

namespace TripleObjective

private theorem below_antisymm {X : Type} (G : Network X) (valid : G.valid)
    {u v : Fin G.vertices} (h : G.below u v) (r : G.below v u) : u = v := by
  obtain he | ⟨w, hw, edge⟩ := Relation.ReflTransGen.cases_tail h
  · exact he
  · exact (valid.1 w u edge (r.trans hw)).elim

private theorem unique_below_common {X : Type} (G : Network X) (valid : G.valid)
    {p : Pair X} {v u : Fin G.vertices} (hv : G.uniqueAt p v) (hu : G.common p u) :
    G.below v u := by
  let strict (a b : Fin G.vertices) := G.below a b ∧ a ≠ b
  let _ : Std.Irrefl strict := ⟨fun _ h => h.2 rfl⟩
  let _ : IsTrans (Fin G.vertices) strict :=
    ⟨fun a b c hab hbc =>
      ⟨hbc.1.trans hab.1, fun he => hab.2 (below_antisymm G valid hab.1 (he ▸ hbc.1))⟩⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl strict
  obtain ⟨w, ⟨hc, hw⟩, minimal⟩ := wf.has_min
    {z | G.common p z ∧ G.below z u} ⟨u, hu, Relation.ReflTransGen.refl⟩
  have hminimal : G.minimalCommon p w := by
    refine ⟨hc, ?_⟩
    intro q hq hqw
    by_contra hne
    exact minimal q ⟨hq, hw.trans hqw⟩ ⟨hqw, hne⟩
  have he := hv.2 w hminimal
  simpa only [he] using hw

private theorem pair_mem {X : Type} [Fintype X] [DecidableEq X] {x y : X}
    (hne : x ≠ y) : pair x y ∈ leafPairs X := by
  simp [pair, leafPairs, hne]

/-- Well-defined LCAs induce a closed cluster model and preserve display. -/
theorem network_to_cluster (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (G : Network X) (valid : G.valid) : ∃ C : ClusterModel X, C.valid ∧
      C.active = G.uniquePairs ∧
      (∀ p ∈ C.active, ∀ v, G.uniqueAt p v →
        ∀ x, x ∈ C.descendants p ↔ G.below (G.leaf x) v) ∧
      ∀ a t, G.displays a t ↔ C.displays a t := by
  classical
  let C : ClusterModel X :=
    ⟨G.uniquePairs, fun p =>
      if h : ∃ v, G.uniqueAt p v then Finset.univ.filter (fun x => G.below (G.leaf x) h.choose)
      else ∅⟩
  have active (p : Pair X) : p ∈ C.active ↔ p ∈ leafPairs X ∧ ∃ v, G.uniqueAt p v := by
    simp [C, Network.uniquePairs]
  have mem_desc (p : Pair X) (v : Fin G.vertices) (h : G.uniqueAt p v) (x : X) :
      x ∈ C.descendants p ↔ G.below (G.leaf x) v := by
    let ex : ∃ w, G.uniqueAt p w := ⟨v, h⟩
    have he := h.2 ex.choose ex.choose_spec.1
    simp [C, dite_eq_left ex, he]
  have compare_iff {p q : Pair X} (mp : p ∈ leafPairs X) (mq : q ∈ leafPairs X)
      {v u : Fin G.vertices} (vp : G.uniqueAt p v) (uq : G.uniqueAt q u) :
      C.compares p q ↔ G.below v u := by
    constructor
    · intro h
      exact unique_below_common G valid vp fun x hx => (mem_desc q u uq x).mp (h.2.2 hx)
    · intro h
      refine ⟨(active p).mpr ⟨mp, v, vp⟩, (active q).mpr ⟨mq, u, uq⟩, ?_⟩
      intro x hx
      exact (mem_desc q u uq x).mpr (h.trans (vp.1.1 x hx))
  refine ⟨C, ⟨?_, ?_, ?_⟩, rfl, fun p _ => mem_desc p, ?_⟩
  · intro p h
    exact ((active p).mp h).1
  · intro p h x hx
    obtain ⟨_, v, hv⟩ := (active p).mp h
    exact (mem_desc p v hv x).mpr (hv.1.1 x hx)
  · intro p hp q hq hpq x hx
    obtain ⟨mp, v, hv⟩ := (active p).mp hp
    obtain ⟨mq, u, hu⟩ := (active q).mp hq
    exact (mem_desc q u hu x).mpr (((compare_iff mp mq hv hu).mp ⟨hp, hq, hpq⟩).trans
      ((mem_desc p v hv x).mp hx))
  · intro a t
    constructor
    · rintro ⟨ht, v, u, hp, hq, hvu, hne, hr⟩
      have mp := pair_mem ht.1
      have mq := pair_mem ht.2.1
      refine ⟨ht, (compare_iff mp mq hp hq).mpr hvu,
        fun hc => hne (below_antisymm G valid hvu ((compare_iff mq mp hq hp).mp hc)), ?_⟩
      rcases hr with ha | hr
      · exact Or.inl ha
      have mr := pair_mem ht.2.2
      exact Or.inr ⟨(compare_iff mq mr hq hr).mpr Relation.ReflTransGen.refl,
        (compare_iff mr mq hr hq).mpr Relation.ReflTransGen.refl⟩
    · rintro ⟨ht, hpq, hqp, hr⟩
      obtain ⟨mp, v, hp⟩ := (active _).mp hpq.1
      obtain ⟨mq, u, hq⟩ := (active _).mp hpq.2.1
      refine ⟨ht, v, u, hp, hq, (compare_iff mp mq hp hq).mp hpq, ?_, ?_⟩
      · rintro rfl
        exact hqp ((compare_iff mq mp hq hp).mpr Relation.ReflTransGen.refl)
      · rcases hr with ha | ⟨hqr, hrq⟩
        · exact Or.inl ha
        obtain ⟨mr, w, hw⟩ := (active _).mp hqr.2.1
        have he := below_antisymm G valid ((compare_iff mq mr hq hw).mp hqr)
          ((compare_iff mr mq hw hq).mp hrq)
        exact Or.inr (he ▸ hw)

private theorem display_chain {X : Type} [DecidableEq X] (G : Network X) (valid : G.valid)
    (a : Bool) (x : X) {i j : {v : X // v ≠ x}}
    (path : Relation.TransGen (DisplayRelation G a x) i j) :
    ∃ u v, G.uniqueAt (pair x i.val) u ∧ G.uniqueAt (pair x j.val) v ∧
      G.below u v ∧ u ≠ v := by
  induction path with
  | single edge =>
    obtain ⟨_, u, v, hu, hv, huv, hne, _⟩ := edge
    exact ⟨u, v, hu, hv, huv, hne⟩
  | tail _ edge ih =>
    obtain ⟨u, v, hu, hv, huv, hne⟩ := ih
    obtain ⟨_, v', w, hv', hw, hvw, _, _⟩ := edge
    have he := hv.2 v' hv'.1
    subst v'
    refine ⟨u, w, hu, hw, hvw.trans huv, ?_⟩
    rintro rfl
    exact hne (below_antisymm G valid huv hvw)

/-- The rooted and anchored common-leaf display relations are acyclic. -/
theorem display_acyclic {X : Type} [DecidableEq X] (G : Network X) (valid : G.valid)
    (a : Bool) (x : X) : Acyclic (DisplayRelation G a x) := by
  intro i path
  obtain ⟨u, v, hu, hv, _, hne⟩ := display_chain G valid a x path
  exact hne (hv.2 u hu.1)

/-- The anchored common-leaf relation is a strict partial order. -/
theorem anchor_order {X : Type} [DecidableEq X] (G : Network X) (valid : G.valid)
    (x : X) :
    (∀ i, ¬ DisplayRelation G true x i i) ∧
      ∀ i j k, DisplayRelation G true x i j →
        DisplayRelation G true x j k → DisplayRelation G true x i k := by
  have acyclic := display_acyclic G valid true x
  refine ⟨fun i edge => acyclic i (.single edge), ?_⟩
  intro i j k first second
  have path := Relation.TransGen.tail (.single first) second
  obtain ⟨u, v, hu, hv, huv, hne⟩ := display_chain G valid true x path
  refine ⟨⟨i.property.symm, k.property.symm, ?_⟩, u, v, hu, hv, huv, hne, Or.inl rfl⟩
  intro h
  have he : i = k := Subtype.ext h
  subst k
  exact acyclic i path

/-- Every network's displayed requested arcs form an acyclic subset of the requests. -/
theorem displayed_requests_subgraph {X : Type} [Fintype X] [DecidableEq X] (x : X)
    (arcs : Finset ({v : X // v ≠ x} × {v : X // v ≠ x}))
    (G : Network X) (valid : G.valid) (anchored : Bool) :
    ∃ B ⊆ arcs, B.card = score G anchored (RootedRequests x arcs) ∧
      Acyclic (fun i j => (i, j) ∈ B) := by
  classical
  let B := arcs.filter (fun e => DisplayRelation G anchored x e.1 e.2)
  let request (e : {v : X // v ≠ x} × {v : X // v ≠ x}) : Triple X := ⟨x, e.1.val, e.2.val⟩
  have hinj : Function.Injective request := by
    intro e f h
    exact Prod.ext (Subtype.ext (congrArg Triple.y h)) (Subtype.ext (congrArg Triple.z h))
  refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
  · change B.card = ((arcs.image request).filter (G.displays anchored)).card
    rw [Finset.filter_image]
    exact (Finset.card_image_of_injective _ hinj).symm
  · intro i path
    have lift {a b : {v : X // v ≠ x}}
        (h : Relation.TransGen (fun j k => (j, k) ∈ B) a b) :
        Relation.TransGen (DisplayRelation G anchored x) a b := by
      induction h with
      | single edge => exact .single (Finset.mem_filter.mp edge).2
      | tail _ edge ih => exact .tail ih (Finset.mem_filter.mp edge).2
    exact display_acyclic G valid anchored x i (lift path)

/-- An exact optimum at a Pareto point's forbidden count recovers the point. -/
theorem cap_finds_pareto (S : Finset (ℕ × ℕ)) (p q : ℕ × ℕ)
    (pareto : Nondominated S p) (hq : q ∈ S) (cap : q.2 ≤ p.2)
    (maximal : ∀ r ∈ S, r.2 ≤ p.2 → r.1 ≤ q.1) : q = p := by
  by_contra hne
  exact pareto.2 q hq ⟨maximal p pareto.1 le_rfl, cap, hne⟩

end TripleObjective
