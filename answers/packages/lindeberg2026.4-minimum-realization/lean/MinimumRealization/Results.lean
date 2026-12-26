module

public import MinimumRealization.Defs

public noncomputable section

open Finset

namespace MinimumRealization

variable {X : Type} {m : ℕ}

private theorem least_unique {M : Model X m} {p : Finset X} {u v : Fin m}
    (hu : Least M p u) (hv : Least M p v) : u = v :=
  M.antisymm (hu.2 _ hv.1) (hv.2 _ hu.1)

private theorem singleton_least [DecidableEq X] (M : Model X m) (x : X) :
    Least M {x} (M.leaf x) := by
  refine ⟨?_, fun _ common => common x (mem_singleton_self _)⟩
  intro y hy
  have eq := mem_singleton.mp hy
  subst y
  exact M.refl _

private theorem forced_closed [DecidableEq X] (R : Constraints X) (A : Names X m) :
    ClosedFor R A (Forced R A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u _ h => h.1 u
  · exact fun u v w h1 h2 _ h => h.2.1 u v w (h1 _ h) (h2 _ h)
  · exact fun p hc hs x hx _ h => h.2.2.1 p hc hs x hx
  · exact fun p q hp _ h => h.2.2.2.1 p q hp
  · exact fun r hr u _ h => h.2.2.2.2.1 r hr u
  · exact fun p hc hs z hz _ h => h.2.2.2.2.2 p hc hs z (fun x hx => hz x hx _ h)

theorem saturationIff {X : Type} [DecidableEq X] {m : ℕ}
    {R : Constraints X} (hR : Valid R) (A : Names X m) (ha : Admissible A R) :
    Accepts R A ↔ FixedWitness R A := by
  constructor
  · intro accepts
    have closed := forced_closed R A
    let M : Model X m :=
      { below := Forced R A
        refl := closed.1
        trans := fun h1 h2 => closed.2.1 _ _ _ h1 h2
        antisymm := fun h1 h2 => accepts.2.1 _ _ h1 h2
        leaf := A.leaf
        sinks := by
          intro u
          constructor
          · rintro ⟨x,rfl⟩ v hv
            exact accepts.2.2 x v hv
          · intro minimal
            rcases ha.2.2 u with leaf | ⟨p,hc,hs,eq⟩ | root
            · exact leaf
            · have notEmpty : p.Nonempty := card_pos.mp (by omega)
              obtain ⟨x,hx⟩ := notEmpty
              exact ⟨x,minimal _ (eq ▸ closed.2.2.1 p hc hs x hx)⟩
            · obtain ⟨x⟩ := hR.1
              exact ⟨x,minimal _ (closed.2.2.2.2.1 u root _)⟩ }
    have named {p : Finset X} (hp : Supported R p ∨ p.card = 1) : Least M p (A.f p) := by
      have shape := hp.elim (hR.2 p) Or.inl
      rcases shape with one | two
      · obtain ⟨x,rfl⟩ := card_eq_one.mp one
        rw [ha.1]
        exact singleton_least M x
      · have supported : Supported R p := hp.resolve_right (by omega)
        exact ⟨fun x hx => closed.2.2.1 p two supported x hx,
          fun z hz => closed.2.2.2.2.2 p two supported z hz⟩
    refine ⟨M,rfl, ⟨fun p hp => ⟨A.f p,named hp⟩, ?_⟩,
      fun p hp => named (Or.inl hp), closed.2.2.2.2.1⟩
    intro p q hp u v uLeast vLeast
    have pSupport : Supported R p := ⟨q,Or.inl hp⟩
    have qSupport : Supported R q := ⟨p,Or.inr hp⟩
    rw [least_unique uLeast (named (Or.inl pSupport)),
      least_unique vLeast (named (Or.inl qSupport))]
    exact ⟨(accepts.1 p q hp).mp, fun no => ⟨closed.2.2.2.1 p q hp,
      fun eq => no ((accepts.1 p q hp).mpr eq)⟩⟩
  · rintro ⟨M,leaves,realizes,named,root⟩
    have comparison {p q : Finset X} (hp : R p q) :=
      realizes.2 p q hp _ _ (named p ⟨q,Or.inl hp⟩) (named q ⟨p,Or.inr hp⟩)
    have orderClosed : ClosedFor R A M.below := by
      refine ⟨M.refl, fun _ _ _ h1 h2 => M.trans h1 h2, ?_, ?_, root, ?_⟩
      · intro p _ hp x hx
        rw [← leaves]
        exact (named p hp).1 x hx
      · intro p q hp
        by_cases back : Relation.TransGen R q p
        · rw [(comparison hp).1 back]
          exact M.refl _
        · exact ((comparison hp).2 back).1
      · intro p _ hp z common
        apply (named p hp).2
        simpa [Common,leaves] using common
    refine ⟨?_, fun u v uv vu => M.antisymm (uv _ orderClosed) (vu _ orderClosed), ?_⟩
    · intro p q hp
      exact ⟨(comparison hp).1, fun eq => Classical.byContradiction fun no => ((comparison hp).2 no).2 eq⟩
    · intro x u hu
      have minimal := (M.sinks (A.leaf x)).1 ⟨x,by rw [leaves]⟩
      exact minimal u (hu _ orderClosed)

private def straight {n : ℕ} (p : Finset (Fin n × Bool)) : Prop :=
  ∀ x ∈ p, x.2 = false

private theorem edge_straight {n : ℕ} (i j : Fin n) : straight (edgePair i j) := by
  intro x hx
  rcases mem_insert.mp hx with eq | hx
  · rw [eq]
  · rw [mem_singleton.mp hx]

private theorem private_bent {n : ℕ} (i : Fin n) : ¬ straight (privatePair i) := by
  intro h
  exact Bool.noConfusion (h (i,true) (by simp [privatePair]))

private theorem relation_straight {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Finset (Fin n × Bool)}
    (edge : graphRelation H p q) : ¬ straight p ∧ straight q := by
  obtain ⟨i,j,_,rfl,rfl⟩ := edge
  exact ⟨private_bent i,edge_straight i j⟩

private theorem no_return {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Finset (Fin n × Bool)}
    (edge : graphRelation H p q) : ¬ Relation.TransGen (graphRelation H) q p := by
  intro back
  have startsBent {u v : Finset (Fin n × Bool)}
      (chain : Relation.TransGen (graphRelation H) u v) : ¬ straight u := by
    induction chain with
    | single h => exact (relation_straight h).1
    | tail _ _ ih => exact ih
  exact startsBent back (relation_straight edge).2

private theorem least_pair_internal {n m : ℕ} {M : Model (Fin n × Bool) m}
    {x y : Fin n × Bool} (different : x ≠ y) {v : Fin m}
    (least : Least M {x,y} v) : ∀ z, M.leaf z ≠ v := by
  intro z equal
  have sink := (M.sinks v).1 ⟨z,equal⟩
  have xBelow := least.1 x (by simp)
  have yBelow := least.1 y (by simp)
  exact different (M.leaf.injective ((sink _ xBelow).trans (sink _ yBelow).symm))

private theorem linked {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n} (h : H.Adj i j) :
    graphRelation H (privatePair i) (edgePair i j) := ⟨i,j,h,rfl,rfl⟩

private theorem linked_swap {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n} (h : H.Adj i j) :
    graphRelation H (privatePair j) (edgePair i j) := ⟨j,i,h.symm,rfl,Finset.pair_comm _ _⟩

private theorem model_strict {n m : ℕ} {H : SimpleGraph (Fin n)} {M : Model (Fin n × Bool) m}
    (hM : Realizes M (graphRelation H)) {p q : Finset (Fin n × Bool)}
    (edge : graphRelation H p q) {u v : Fin m} (lu : Least M p u) (lv : Least M q v) :
    M.below u v ∧ u ≠ v :=
  (hM.2 p q edge u v lu lv).2 (no_return edge)

theorem extractColoring {n m : ℕ} {H : SimpleGraph (Fin n)} (hH : NoIsolates H)
    (M : Model (Fin n × Bool) m) (hM : Realizes M (graphRelation H)) :
    Colorable H (m - (2*n+1)) := by
  classical
  have lp (i : Fin n) : ∃ u, Least M (privatePair i) u := by
    obtain ⟨j,hij⟩ := hH.2 i
    exact hM.1 _ (Or.inl ⟨edgePair i j,Or.inl (linked hij)⟩)
  choose u atPair using lp
  have edgeLeast {i j : Fin n} (hij : H.Adj i j) : ∃ w, Least M (edgePair i j) w :=
    hM.1 _ (Or.inl ⟨privatePair i,Or.inr (linked hij)⟩)
  have internal (i : Fin n) : ∀ z, M.leaf z ≠ u i :=
    least_pair_internal (by simp) (atPair i)
  have proper {i j : Fin n} (hij : H.Adj i j) : u i ≠ u j := by
    intro equal
    obtain ⟨w,atW⟩ := edgeLeast hij
    have fromI := model_strict hM (linked hij) (atPair i) atW
    have common : Common M (edgePair i j) (u i) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (atPair i).1 _ (by simp [privatePair])
      · have eq := mem_singleton.mp hx
        subst x
        rw [equal]
        exact (atPair j).1 _ (by simp [privatePair])
    exact fromI.2 (M.antisymm fromI.1 (atW.2 _ common))
  let po : PartialOrder (Fin m) :=
    { le := M.below
      lt := fun u v => M.below u v ∧ ¬ M.below v u
      le_refl := M.refl
      le_trans := fun _ _ _ => M.trans
      le_antisymm := fun _ _ => M.antisymm }
  have point : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hH.1⟩,mem_univ _⟩
  obtain ⟨i,_,highest⟩ := exists_max_image _ (fun i => toLinearExtension (u i)) point
  obtain ⟨j,hij⟩ := hH.2 i
  obtain ⟨w,atW⟩ := edgeLeast hij
  have higher := model_strict hM (linked hij) (atPair i) atW
  let colors := (univ : Finset (Fin n)).image u
  let leaves := (univ : Finset (Fin n × Bool)).image M.leaf
  have notColor : w ∉ colors := by
    intro h
    obtain ⟨t,_,eq⟩ := mem_image.mp h
    have back := highest t (mem_univ t)
    have strict := lt_of_le_of_ne (toLinearExtension.monotone higher.1)
      (fun h => higher.2 (show u i = w from h))
    exact strict.not_ge (eq ▸ back)
  have notLeaf : w ∉ leaves := by
    intro h
    obtain ⟨x,_,hx⟩ := mem_image.mp h
    exact (least_pair_internal (fun he => hij.ne (congrArg Prod.fst he)) atW x) hx
  have apart : Disjoint leaves colors := by
    apply disjoint_left.mpr
    intro z hit color
    obtain ⟨x,_,hx⟩ := mem_image.mp hit
    obtain ⟨t,_,ht⟩ := mem_image.mp color
    exact internal t x (hx.trans ht.symm)
  have total : (insert w (leaves ∪ colors)).card ≤ m := by
    simpa using card_le_card (subset_univ (insert w (leaves ∪ colors)))
  have leafCard : leaves.card = 2*n := by
    rw [show leaves = _ from rfl, card_image_of_injective _ M.leaf.injective]
    simp [Nat.mul_comm]
  rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim notLeaf notColor),
    card_union_of_disjoint apart,leafCard] at total
  let e : colors ≃ Fin colors.card :=
    (Fintype.equivFin colors).trans (finCongr (Fintype.card_coe colors))
  have bound : colors.card ≤ m - (2*n+1) := by omega
  let selection (t : Fin n) : colors := ⟨u t,mem_image_of_mem _ (mem_univ t)⟩
  refine ⟨fun t => Fin.castLE bound (e (selection t)), ?_⟩
  intro x y edge equal
  exact proper edge (congrArg Subtype.val (e.injective (Fin.castLE_injective bound equal)))

private def modelWithLabels {A : Type} [Fintype A] (order : A → A → Prop)
    (reflexive : ∀ v, order v v) (transitive : ∀ {u v w}, order u v → order v w → order u w)
    (antisymmetric : ∀ {u v}, order u v → order v u → u = v)
    (leaf : X ↪ A) (terminal : ∀ v, (∃ x, leaf x = v) ↔ ∀ u, order u v → u = v) :
    Model X (Fintype.card A) :=
  let e := Fintype.equivFin A
  { below := fun i j => order (e.symm i) (e.symm j)
    refl := fun _ => reflexive _
    trans := transitive
    antisymm := fun h1 h2 => e.symm.injective (antisymmetric h1 h2)
    leaf := leaf.trans e.toEmbedding
    sinks := fun i => by
      constructor
      · rintro ⟨x,hx⟩ j h
        apply e.symm.injective
        exact (terminal _).1 ⟨x, (by simpa using congrArg e.symm hx)⟩ _ h
      · intro h
        obtain ⟨x,hx⟩ := (terminal (e.symm i)).2 (fun j hj => by
          have eq := h (e j) (by simpa using hj)
          simpa using congrArg e.symm eq)
        exact ⟨x,by simpa using congrArg e hx⟩ }

private abbrev ColorNode (X C : Type) := X ⊕ (C ⊕ Unit)

private def treeBelow {C : Type} (color : X → C) : ColorNode X C → ColorNode X C → Prop
  | _, .inr (.inr ()) => True
  | .inl x, .inl y => x = y
  | .inl x, .inr (.inl j) => color x = j
  | .inr (.inl i), .inr (.inl j) => i = j
  | _, _ => False

private theorem tree_refl {C : Type} (color : X → C) (v : ColorNode X C) :
    treeBelow color v v := by
  rcases v with x | (i | ⟨⟩) <;> simp [treeBelow]

private theorem tree_trans {C : Type} {color : X → C} {u v w : ColorNode X C}
    (uv : treeBelow color u v) (vw : treeBelow color v w) : treeBelow color u w := by
  rcases u with u | (u | ⟨⟩) <;> rcases v with v | (v | ⟨⟩) <;>
    rcases w with w | (w | ⟨⟩) <;> simp_all [treeBelow]

private theorem tree_antisymm {C : Type} {color : X → C} {u v : ColorNode X C}
    (uv : treeBelow color u v) (vu : treeBelow color v u) : u = v := by
  rcases u with u | (u | ⟨⟩) <;> rcases v with v | (v | ⟨⟩) <;>
    simp_all [treeBelow]

private theorem tree_chain {C : Type} {color : X → C} {v i j : ColorNode X C}
    (hi : treeBelow color v i) (hj : treeBelow color v j) :
    treeBelow color i j ∨ treeBelow color j i := by
  rcases v with v | (v | ⟨⟩) <;> rcases i with i | (i | ⟨⟩) <;>
    rcases j with j | (j | ⟨⟩) <;> simp_all [treeBelow]

private theorem tree_minimal {C : Type} [Nonempty X] {color : X → C} (onto : Function.Surjective color)
    (v : ColorNode X C) :
    (∃ x, Sum.inl x = v) ↔ ∀ u, treeBelow color u v → u = v := by
  constructor
  · rintro ⟨x,rfl⟩ u hu
    rcases u with y | (i | ⟨⟩) <;> simp_all [treeBelow]
  · intro minimal
    rcases v with x | (i | ⟨⟩)
    · exact ⟨x,rfl⟩
    · obtain ⟨x,hx⟩ := onto i
      exact ⟨x,minimal (.inl x) hx⟩
    · obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨x,minimal (.inl x) trivial⟩

private def colorModel {C : Type} [Fintype X] [Fintype C] [Nonempty X]
    (color : X → C) (onto : Function.Surjective color) : Model X (Fintype.card (ColorNode X C)) :=
  modelWithLabels (treeBelow color) (tree_refl color) tree_trans tree_antisymm
    ⟨Sum.inl, Sum.inl_injective⟩ (tree_minimal onto)

private theorem color_model_tree {C : Type} [Fintype X] [Fintype C] [Nonempty X]
    (color : X → C) (onto : Function.Surjective color) : HasKind (colorModel color onto) .tree := by
  let e := Fintype.equivFin (ColorNode X C)
  exact ⟨⟨e (.inr (.inr ())),fun u => by
    change treeBelow color (e.symm u) (e.symm (e (.inr (.inr ()))))
    rw [Equiv.symm_apply_apply]
    rcases e.symm u with x | (i | ⟨⟩) <;> simp [treeBelow]⟩,
    fun _ _ _ hi hj => tree_chain hi hj⟩

private theorem color_pair_lca {C : Type} [Fintype X] [Fintype C] [Nonempty X] [DecidableEq X] [DecidableEq C]
    (color : X → C) (onto : Function.Surjective color) (x y : X) (different : x ≠ y) :
    let v : ColorNode X C := if color x = color y then .inr (.inl (color x)) else .inr (.inr ())
    Least (colorModel color onto) {x,y} ((Fintype.equivFin (ColorNode X C)) v) := by
  classical
  let e := Fintype.equivFin (ColorNode X C)
  let v : ColorNode X C := if color x = color y then .inr (.inl (color x)) else .inr (.inr ())
  refine ⟨?_,?_⟩
  · intro z hz
    change treeBelow color (e.symm (e (.inl z))) (e.symm (e v))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rcases mem_insert.mp hz with eq | hz
    · subst z
      by_cases same : color x = color y <;> simp [v,same,treeBelow]
    · have eq := mem_singleton.mp hz
      subst z
      by_cases same : color x = color y <;> simp [v,same,treeBelow]
  · intro u common
    have hx := common x (by simp)
    have hy := common y (by simp)
    change treeBelow color (e.symm (e (.inl x))) (e.symm u) at hx
    change treeBelow color (e.symm (e (.inl y))) (e.symm u) at hy
    change treeBelow color (e.symm (e v)) (e.symm u)
    rw [Equiv.symm_apply_apply] at hx hy ⊢
    generalize hNode : e.symm u = node at hx hy ⊢
    rcases node with z | (i | ⟨⟩)
    · simp [treeBelow] at hx hy
      exact (different (hx.trans hy.symm)).elim
    · simp [treeBelow] at hx hy
      have same := hx.trans hy.symm
      simp [v,same,treeBelow,hy]
    · exact trivial

theorem coloredTree {n k : ℕ} {H : SimpleGraph (Fin n)} (hH : NoIsolates H)
    (hc : Colorable H k) : Budget (graphRelation H) .tree (2*n+k+1) := by
  classical
  obtain ⟨f,proper⟩ := hc
  let colors := univ.image f
  let color (x : Fin n × Bool) : colors := ⟨f x.1,mem_image_of_mem _ (mem_univ _)⟩
  have onto : Function.Surjective color := by
    intro y
    obtain ⟨i,_,eq⟩ := mem_image.mp y.property
    exact ⟨(i,false),Subtype.ext eq⟩
  let nonempty : Nonempty (Fin n × Bool) := ⟨(⟨0,hH.1⟩,false)⟩
  let M := colorModel color onto
  let e := Fintype.equivFin (ColorNode (Fin n × Bool) colors)
  have low (i : Fin n) : Least M (privatePair i) (e (.inr (.inl (color (i,false))))) := by
    simpa [privatePair,color] using color_pair_lca color onto (i,false) (i,true) (by simp)
  have high {i j : Fin n} (hij : H.Adj i j) : Least M (edgePair i j) (e (.inr (.inr ()))) := by
    have different : (i,false) ≠ (j,false) := fun eq => hij.ne (congrArg Prod.fst eq)
    have separate : color (i,false) ≠ color (j,false) := fun eq => proper i j hij (congrArg Subtype.val eq)
    simpa [edgePair,separate] using color_pair_lca color onto (i,false) (j,false) different
  have total : Fintype.card (ColorNode (Fin n × Bool) colors) ≤ 2*n+k+1 := by
    have byUniverse : colors.card ≤ k := by
      simpa using card_le_card (subset_univ colors)
    simp [ColorNode,Fintype.card_coe,Nat.mul_comm]
    omega
  refine ⟨_,total,M,color_model_tree color onto, ?_, ?_⟩
  · intro p has
    rcases has with ⟨q,left | right⟩ | one
    · obtain ⟨i,j,_,rfl,rfl⟩ := left
      exact ⟨_,low i⟩
    · obtain ⟨i,j,hij,rfl,rfl⟩ := right
      exact ⟨_,high hij⟩
    · obtain ⟨x,rfl⟩ := card_eq_one.mp one
      exact ⟨_,singleton_least M x⟩
  · intro p q edge u v lu lv
    refine ⟨fun cycle => (no_return edge cycle).elim, fun _ => ?_⟩
    obtain ⟨i,j,hij,rfl,rfl⟩ := edge
    rw [least_unique lu (low i),least_unique lv (high hij)]
    refine ⟨?_, fun equal => ?_⟩
    · change treeBelow color (e.symm (e (.inr (.inl _)))) (e.symm (e (.inr (.inr ()))))
      simp [treeBelow]
    · have eq := e.injective equal
      injection eq with h
      cases h

private theorem tree_budget {X : Type} {R : Constraints X} {b : ℕ} (kind : Kind)
    (h : Budget R .tree b) : Budget R kind b := by
  obtain ⟨m,le,M,tree,realizes⟩ := h
  refine ⟨m,le,M,?_,realizes⟩
  cases kind with
  | dag => trivial
  | network => exact tree.1
  | tree => exact tree

theorem fixedBudgetTransfer {n k : ℕ} {H : SimpleGraph (Fin n)}
    (hH : NoIsolates H) (kind : Kind) :
    Budget (graphRelation H) kind (2*n+k+1) ↔ Colorable H k := by
  constructor
  · rintro ⟨m,bound,M,_,realizes⟩
    obtain ⟨color,proper⟩ := extractColoring hH M realizes
    have le : m - (2*n+1) ≤ k := by omega
    exact ⟨fun i => Fin.castLE le (color i), fun i j adj eq =>
      proper i j adj (Fin.castLE_injective le eq)⟩
  · exact fun proper => tree_budget kind (coloredTree hH proper)

theorem exactChromaticValue {n c : ℕ} {H : SimpleGraph (Fin n)}
    (hH : NoIsolates H) (hc : Chromatic H c) (kind : Kind) :
    Minimum (graphRelation H) kind (2*n+c+1) := by
  refine ⟨(fixedBudgetTransfer hH kind).mpr hc.1, ?_⟩
  rintro t ⟨m,bound,M,_,realizes⟩
  have color := extractColoring hH M realizes
  have le := hc.2 _ color
  obtain ⟨color,_⟩ := color
  have positive : 0 < m - (2*n+1) := Nat.zero_lt_of_lt (color ⟨0,hH.1⟩).isLt
  omega

private theorem support_witness [Fintype X] [DecidableEq X] {R : Constraints X}
    (hR : Valid R) (M : Model X m) (hM : Realizes M R)
    (extra : Finset (Fin m)) (extraHasLeaf : ∀ v ∈ extra, ∃ x, M.below (M.leaf x) v) :
    ∃ m' ≤ Fintype.card X + pairCount R + extra.card, ∃ M' : Model X m',
      Realizes M' R ∧ (∀ r ∈ extra, (∀ x, M.below x r) → Rooted M') := by
  classical
  let pairs := (univ : Finset (Finset X)).filter (fun p => p.card = 2 ∧ Supported R p)
  have demand (p : pairs) : ∃ v, Least M p.val v :=
    hM.1 _ (Or.inl (mem_filter.mp p.property).2.2)
  choose join atJoin using demand
  let leaves := (univ : Finset X).image M.leaf
  let inner := (univ : Finset pairs).image join
  let keep := leaves ∪ (inner ∪ extra)
  have leafMem (x : X) : M.leaf x ∈ keep :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have joinMem (p : pairs) : join p ∈ keep :=
    mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  let lab : X ↪ keep := ⟨fun x => ⟨M.leaf x,leafMem x⟩,
    fun _ _ eq => M.leaf.injective (congrArg Subtype.val eq)⟩
  have hasLeaf (v : keep) : ∃ x, M.below (M.leaf x) v.val := by
    rcases mem_union.mp v.property with inLeaves | other
    · obtain ⟨x,_,eq⟩ := mem_image.mp inLeaves
      exact ⟨x,eq ▸ M.refl _⟩
    · rcases mem_union.mp other with atPair | rest
      · obtain ⟨p,_,eq⟩ := mem_image.mp atPair
        have size := (mem_filter.mp p.property).2.1
        obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < p.val.card)
        exact ⟨x,eq ▸ (atJoin p).1 x hx⟩
      · exact extraHasLeaf _ rest
  let M' := modelWithLabels (fun u v : keep => M.below u.val v.val)
    (fun _ => M.refl _) (fun uv vw => M.trans uv vw)
    (fun uv vu => Subtype.ext (M.antisymm uv vu)) lab
    (fun v => by
      constructor
      · rintro ⟨x,rfl⟩ u closes
        apply Subtype.ext
        exact (M.sinks (M.leaf x)).1 ⟨x,rfl⟩ _ closes
      · intro minimal
        obtain ⟨x,below⟩ := hasLeaf v
        exact ⟨x,minimal (lab x) below⟩)
  let e := Fintype.equivFin keep
  have preserved {p : Finset X} {v : Fin m} (mem : v ∈ keep) (lv : Least M p v) :
      Least M' p (e ⟨v,mem⟩) := by
    constructor
    · intro x hx
      change M.below (e.symm (e (lab x))).val (e.symm (e ⟨v,mem⟩)).val
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact lv.1 x hx
    · intro z common
      change M.below (e.symm (e ⟨v,mem⟩)).val (e.symm z).val
      rw [Equiv.symm_apply_apply]
      apply lv.2
      intro x hx
      have inside := common x hx
      change M.below (e.symm (e (lab x))).val (e.symm z).val at inside
      rw [Equiv.symm_apply_apply] at inside
      exact inside
  have retained {p : Finset X} (hp : Supported R p ∨ p.card = 1) :
      ∃ v, ∃ h : v ∈ keep, Least M p v := by
    have shape := hp.elim (hR.2 p) Or.inl
    rcases shape with one | two
    · obtain ⟨x,rfl⟩ := card_eq_one.mp one
      exact ⟨M.leaf x,leafMem x,singleton_least M x⟩
    · let pp : pairs := ⟨p,mem_filter.mpr ⟨mem_univ _,two,hp.resolve_right (by omega)⟩⟩
      exact ⟨join pp,joinMem pp,atJoin pp⟩
  have count : Fintype.card keep ≤ Fintype.card X + pairCount R + extra.card := by
    have cLeaves : leaves.card = Fintype.card X := by
      rw [show leaves = _ from rfl,card_image_of_injective _ M.leaf.injective,card_univ]
    have cInner : inner.card ≤ pairCount R := by
      have le : inner.card ≤ Fintype.card pairs := card_image_le.trans_eq card_univ
      rw [Fintype.card_coe] at le
      exact le
    have cKeep : keep.card ≤ leaves.card + (inner.card + extra.card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    rw [Fintype.card_coe]
    omega
  refine ⟨_,count,M',⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨v,mem,lv⟩ := retained hp
    exact ⟨_,preserved mem lv⟩
  · intro p q edge u v lu lv
    obtain ⟨u0,mu,hu⟩ := retained (Or.inl ⟨q,Or.inl edge⟩)
    obtain ⟨v0,mv,hv⟩ := retained (Or.inl ⟨p,Or.inr edge⟩)
    rw [least_unique lu (preserved mu hu),least_unique lv (preserved mv hv)]
    obtain ⟨cyclic,strict⟩ := hM.2 p q edge u0 v0 hu hv
    refine ⟨fun cycle => congrArg e (Subtype.ext (cyclic cycle)),fun no => ?_⟩
    obtain ⟨le,ne⟩ := strict no
    refine ⟨?_,fun eq => ne (congrArg Subtype.val (e.injective eq))⟩
    change M.below (e.symm (e ⟨u0,mu⟩)).val (e.symm (e ⟨v0,mv⟩)).val
    simpa using le
  · intro r mem highest
    have rk : r ∈ keep := mem_union_right _ (mem_union_right _ mem)
    refine ⟨e ⟨r,rk⟩,fun v => ?_⟩
    change M.below (e.symm v).val (e.symm (e ⟨r,rk⟩)).val
    simpa using highest (e.symm v).val

theorem dagSupportBound {X : Type} [Fintype X] [DecidableEq X] {R : Constraints X}
    (hR : Valid R) (h : ∃ b, Budget R .dag b) :
    Budget R .dag (Fintype.card X + pairCount R) := by
  obtain ⟨_,m,_,M,_,realizes⟩ := h
  obtain ⟨m',size,M',witness,_⟩ := support_witness hR M realizes ∅
    (fun _ h => (notMem_empty _ h).elim)
  exact ⟨m',by simpa using size,M',trivial,witness⟩

theorem networkSupportBound {X : Type} [Fintype X] [DecidableEq X] {R : Constraints X}
    (hR : Valid R) (h : ∃ b, Budget R .network b) :
    Budget R .network (Fintype.card X + pairCount R + 1) := by
  obtain ⟨_,m,_,M,⟨r,root⟩,realizes⟩ := h
  have extra : ∀ v ∈ ({r} : Finset (Fin m)), ∃ x, M.below (M.leaf x) v := by
    intro v hv
    have eq := mem_singleton.mp hv
    subst v
    obtain ⟨x⟩ := hR.1
    exact ⟨x,root _⟩
  obtain ⟨m',size,M',witness,rooted⟩ := support_witness hR M realizes {r} extra
  exact ⟨m',by simpa using size,M',rooted r (mem_singleton_self _) root,witness⟩

end MinimumRealization
