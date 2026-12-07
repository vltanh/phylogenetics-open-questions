module

public import LcaSubset.Defs

public section

open Finset Relation
open LcaSubset.Taxon

namespace LcaSubset

variable {X V : Type} [DecidableEq V]

private noncomputable def layer (p : Pair (Taxon V)) : ℕ := by
  classical
  exact if anchor ∈ p then if ∃ i, a i ∈ p then 1 else 2 else 0

private theorem guard_layer (i : V) : layer (guard i).1 < layer (guard i).2 := by
  simp [layer, guard, leftPair]

private theorem link_layer (e : V × V) : layer (link e).1 < layer (link e).2 := by
  simp [layer, link, leftPair, rightPair]

private theorem layer_enc [Fintype V] {arcs : Finset (V × V)} {e : Obs (Taxon V)}
    (he : e ∈ encode arcs) : layer e.1 < layer e.2 := by
  rcases mem_union.mp he with hg | hl
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    exact guard_layer i
  · obtain ⟨e, _, rfl⟩ := mem_image.mp hl
    exact link_layer e

private theorem impossible_return [Fintype V] {arcs : Finset (V × V)}
    {s : Table (Taxon V)} (sub : s ⊆ encode arcs) {e : Obs (Taxon V)} (he : e ∈ s) :
    ¬ returns s e.1 e.2 := by
  have decreasing {p q : Pair (Taxon V)} (path : returns s p q) : layer q < layer p := by
    induction path with
    | single h => exact layer_enc (sub h)
    | tail _ h ih => exact ih.trans (layer_enc (sub h))
  exact fun back => (layer_enc (sub he)).not_gt (decreasing back)

private theorem leastAt_unique {g : Model X} {p : Pair X} {x y : Fin g.size}
    (hx : leastAt g p x) (hy : leastAt g p y) : x = y :=
  g.antisymm x y (hx.2 _ hy.1) (hy.2 _ hx.1)

private noncomputable def loc (g : Model (Taxon V)) (p : Pair (Taxon V)) : Fin g.size := by
  classical
  exact if h : ∃ v, leastAt g p v then h.choose else g.leaf anchor

omit [DecidableEq V] in
private theorem loc_spec {g : Model (Taxon V)} {p : Pair (Taxon V)}
    (h : ∃ v, leastAt g p v) : leastAt g p (loc g p) := by
  unfold loc
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem used_left {s : Table X} {e : Obs X} (he : e ∈ s) : used s e.1 :=
  Or.inr ⟨e, he, Or.inl rfl⟩

private theorem used_right {s : Table X} {e : Obs X} (he : e ∈ s) : used s e.2 :=
  Or.inr ⟨e, he, Or.inr rfl⟩

private noncomputable def tokenLoc (g : Model (Taxon V)) (i : V × Bool) : Fin g.size :=
  loc g (if i.2 then leftPair i.1 else rightPair i.1)

private theorem guard_implies [Fintype V] {arcs : Finset (V × V)}
    {s : Table (Taxon V)} {g : Model (Taxon V)} (sub : s ⊆ encode arcs) (valid : realizes g s)
    {i : V} (present : guard i ∈ s) :
    g.below (loc g (rightPair i)) (loc g (leftPair i)) := by
  have low := loc_spec (valid.2.1 _ (used_left present))
  have high := loc_spec (valid.2.1 _ (used_right present))
  have strict := (valid.2.2 _ present _ _ low high).2 (impossible_return sub present)
  have bBelow := g.transitive (low.1 (b i) (by simp [guard])) strict.1
  have anchorBelow := high.1 anchor (by simp [guard, leftPair])
  classical
  by_cases existsLeast : ∃ v, leastAt g (rightPair i) v
  · apply (loc_spec existsLeast).2
    intro x hx
    rcases (show x = anchor ∨ x = b i from by simpa [rightPair] using hx) with rfl | rfl
    · exact anchorBelow
    · exact bBelow
  · unfold loc
    rw [dite_eq_right existsLeast]
    exact anchorBelow

private theorem token_edge [Fintype V] {arcs : Finset (V × V)}
    {s : Table (Taxon V)} {g : Model (Taxon V)} (sub : s ⊆ encode arcs) (valid : realizes g s)
    {i j : V × Bool} (edge : splitEdges s i j) :
    g.below (tokenLoc g i) (tokenLoc g j) ∧
      (tokenLoc g i = tokenLoc g j → i.2 = false ∧ j.2 = true) := by
  rcases i with ⟨u, tag⟩
  rcases j with ⟨v, target⟩
  rcases edge with guardEdge | linkEdge
  · obtain ⟨rfl, h, present⟩ := guardEdge
    cases h
    exact ⟨by simpa [tokenLoc] using guard_implies sub valid present, fun _ => ⟨rfl,rfl⟩⟩
  · obtain ⟨rfl, rfl, present⟩ := linkEdge
    have strict := (valid.2.2 _ present _ _
      (loc_spec (valid.2.1 _ (used_left present)))
      (loc_spec (valid.2.1 _ (used_right present)))).2 (impossible_return sub present)
    exact ⟨by simpa [tokenLoc, link] using strict.1,
      fun eq => (strict.2 (by simpa [tokenLoc, link] using eq)).elim⟩

theorem split_necessary {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (s : Table (Taxon V)) (sub : s ⊆ encode arcs)
    (ok : feasible s) : acyclic (splitEdges s) := by
  obtain ⟨g, valid⟩ := ok
  have lift {i j : V × Bool} (path : TransGen (splitEdges s) i j) :
      g.below (tokenLoc g i) (tokenLoc g j) ∧
        (tokenLoc g i = tokenLoc g j → i.2 = false ∧ j.2 = true) := by
    induction path with
    | single edge => exact token_edge sub valid edge
    | @tail a b path edge ih =>
      obtain ⟨below, equalTags⟩ := token_edge sub valid edge
      refine ⟨g.transitive ih.1 below, ?_⟩
      intro eq
      have same := g.antisymm _ _ ih.1 (eq ▸ below)
      have ha := (ih.2 same).2
      have hb := (equalTags (same.symm.trans eq)).1
      exact (Bool.noConfusion (ha.symm.trans hb))
  intro i path
  obtain ⟨h1, h2⟩ := (lift path).2 rfl
  exact Bool.noConfusion (h1.symm.trans h2)

private theorem rank_of_acyclic {A : Type} [Fintype A] {edges : A → A → Prop} (ok : acyclic edges) :
    ∃ rank : A → ℕ, Function.Injective rank ∧ ∀ i j, edges i j → rank i < rank j := by
  classical
  let order : PartialOrder A :=
    { le := fun i j => i = j ∨ TransGen edges i j
      le_refl := fun _ => Or.inl rfl
      le_trans := by
        intro i j k h1 h2
        rcases h1 with rfl | p
        · exact h2
        · rcases h2 with rfl | q
          · exact Or.inr p
          · exact Or.inr (p.trans q)
      le_antisymm := by
        intro i j h1 h2
        rcases h1 with eq | p
        · exact eq
        · rcases h2 with eq | q
          · exact eq.symm
          · exact (ok i (p.trans q)).elim }
  let finite : Fintype (LinearExtension A) := ‹Fintype A›
  let f : LinearExtension A ≃o Fin (Fintype.card (LinearExtension A)) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension A) rfl).symm
  have inj : Function.Injective (toLinearExtension : A →o LinearExtension A) := fun _ _ h => h
  refine ⟨fun i => (f (toLinearExtension i)).val, Fin.val_injective.comp (f.injective.comp inj), ?_⟩
  intro i j edge
  have le : i ≤ j := Or.inr (.single edge)
  have ne : i ≠ j := fun eq => ok i (.single (eq ▸ edge))
  exact f.strictMono (lt_of_le_of_ne (toLinearExtension.monotone le) (fun eq => ne (inj eq)))

private def key (rank : V × Bool → ℕ) : Taxon V → ℕ
  | anchor => 0
  | a i => 3 * rank (i, true) + 1
  | b i => 3 * rank (i, false) + 2
  | c i => 3 * rank (i, false) + 1

omit [DecidableEq V] in
private theorem key_injective {rank : V × Bool → ℕ} (inj : Function.Injective rank) :
    Function.Injective (key rank) := by
  intro x y equal
  cases x <;> cases y <;> simp only [key] at equal <;> try rfl
  case a.a i j =>
    exact congrArg a (congrArg Prod.fst (inj (show rank (i,true) = rank (j,true) by omega)))
  case b.b i j =>
    exact congrArg b (congrArg Prod.fst (inj (show rank (i,false) = rank (j,false) by omega)))
  case c.c i j =>
    exact congrArg c (congrArg Prod.fst (inj (show rank (i,false) = rank (j,false) by omega)))
  case a.c i j =>
    have eq := inj (show rank (i,true) = rank (j,false) by omega)
    exact (Bool.noConfusion (congrArg Prod.snd eq))
  case c.a i j =>
    have eq := inj (show rank (i,false) = rank (j,true) by omega)
    exact (Bool.noConfusion (congrArg Prod.snd eq))
  all_goals exfalso; omega

private theorem descending_order {A : Type} [Fintype A] (key : A → ℕ) (inj : Function.Injective key) :
    ∃ o : A ≃ Fin (Fintype.card A), ∀ x y, key x < key y → (o y).val < (o x).val := by
  classical
  let order : LinearOrder A := LinearOrder.lift' key inj
  let f := (Fintype.orderIsoFinOfCardEq A rfl).symm
  refine ⟨f.toEquiv.trans Fin.revPerm, ?_⟩
  intro x y lt
  have xy : x < y := lt
  exact Fin.rev_lt_rev.mpr (f.strictMono xy)

private def spineBelow (n u v : ℕ) : Prop :=
  if v < n then u = v else v - n ≤ (if u < n then u else u - n)

private theorem spine_trans {n u v w : ℕ}
    (uv : spineBelow n u v) (vw : spineBelow n v w) : spineBelow n u w := by
  unfold spineBelow at *
  split at vw
  next hw =>
    subst w
    exact uv
  next hw =>
    by_cases hv : v < n
    · simp [hv] at uv vw
      subst u
      simp [hw,hv,vw]
    · simp [hv] at uv vw
      simp [hw]
      omega

private theorem spine_antisymm {n u v : ℕ}
    (uv : spineBelow n u v) (vu : spineBelow n v u) : u = v := by
  unfold spineBelow at *
  by_cases hu : u < n
  · exact (by simpa [hu] using vu : v = u).symm
  · by_cases hv : v < n
    · simpa [hv] using uv
    · simp [hu,hv] at uv vu
      omega

private def spineModel {n : ℕ} (order : X ≃ Fin n) : Model X where
  size := n + (n - 1)
  leaf := order.toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right n (n - 1)))
  below u v := spineBelow n u.val v.val
  refl v := by unfold spineBelow; split <;> simp_all
  transitive := fun uv vw => spine_trans uv vw
  antisymm := fun _ _ uv vu => Fin.val_injective (spine_antisymm uv vu)
  terminal v := by
    by_cases h : v.val < n
    · refine ⟨fun _ => ⟨order.symm ⟨v.val, h⟩, ?_⟩, fun _ u huv => ?_⟩
      · apply Fin.val_injective
        have eq := order.apply_symm_apply ⟨v.val,h⟩
        exact congrArg (fun z : Fin n => z.val) eq
      · exact Fin.val_injective (by simpa [spineBelow, h] using huv)
    · have bound : v.val - n < n := by have := v.isLt; omega
      let x := order.symm (⟨v.val - n, bound⟩ : Fin n)
      have eq : (order x).val = v.val - n := congrArg Fin.val (order.apply_symm_apply _)
      refine ⟨fun minimal => ?_, ?_⟩
      · have falls : spineBelow n (order x).val v.val :=
          by simp [spineBelow, h, eq, bound]
        have same := congrArg Fin.val (minimal ((order.toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right n (n - 1)))) x) falls)
        change (order x).val = v.val at same
        omega
      · rintro ⟨y, leaf⟩
        have vy : v.val = (order y).val := (congrArg Fin.val leaf).symm
        exact (h (vy ▸ (order y).isLt)).elim

private def firstNode {n : ℕ} (order : X ≃ Fin n) {x y : X} (ne : x ≠ y) :
    Fin (spineModel order).size :=
  ⟨n + min (order x).val (order y).val, by
    have hx := (order x).isLt
    have hy := (order y).isLt
    have hv : (order x).val ≠ (order y).val := fun e => ne (order.injective (Fin.val_injective e))
    change _ < n + (n - 1)
    omega⟩

private theorem spine_lca {n : ℕ} (order : X ≃ Fin n) [DecidableEq X] {x y : X} (ne : x ≠ y) :
    leastAt (spineModel order) {x,y} (firstNode order ne) := by
  constructor
  · intro z hz
    rcases mem_insert.mp hz with ez | zIn
    · subst z
      change spineBelow n (order x).val (n + min (order x).val (order y).val)
      simp [spineBelow, (order x).isLt]
    · have e := mem_singleton.mp zIn
      subst z
      change spineBelow n (order y).val (n + min (order x).val (order y).val)
      simp [spineBelow, (order y).isLt]
  · intro w common
    have hx := common x (by simp)
    have hy := common y (by simp)
    change spineBelow n (order x).val w.val at hx
    change spineBelow n (order y).val w.val at hy
    change spineBelow n (n + min (order x).val (order y).val) w.val
    by_cases low : w.val < n
    · simp [spineBelow,low] at hx hy
      exact (ne (order.injective (Fin.val_injective (hx.trans hy.symm)))).elim
    · simp [spineBelow,low,(order x).isLt,(order y).isLt] at hx hy ⊢
      omega

private theorem spine_order {n : ℕ} {order : X ≃ Fin n} {a b c d : X} (ab : a ≠ b) (cd : c ≠ d)
    (strict : min (order c).val (order d).val < min (order a).val (order b).val) :
    (spineModel order).below (firstNode order ab) (firstNode order cd) ∧
      firstNode order ab ≠ firstNode order cd := by
  refine ⟨?_, fun e => ?_⟩
  · change spineBelow n (n + min (order a).val (order b).val) (n + min (order c).val (order d).val)
    simp [spineBelow, strict.le]
  · have eq := congrArg Fin.val e
    change n + min (order a).val (order b).val = n + min (order c).val (order d).val at eq
    omega

private theorem encoded_kind [Fintype V] {arcs : Finset (V × V)} {e : Obs (Taxon V)}
    (he : e ∈ encode arcs) : (∃ i, e = guard i) ∨ (∃ arc ∈ arcs, e = link arc) := by
  rcases mem_union.mp he with hg | hl
  · obtain ⟨i, _, h⟩ := mem_image.mp hg
    exact Or.inl ⟨i,h.symm⟩
  · obtain ⟨arc, ha, h⟩ := mem_image.mp hl
    exact Or.inr ⟨arc,ha,h.symm⟩

private theorem encoded_legal [Fintype V] {arcs : Finset (V × V)} {s : Table (Taxon V)}
    (sub : s ⊆ encode arcs) : valid s := by
  intro e he
  rcases encoded_kind (sub he) with ⟨i,rfl⟩ | ⟨arc,_,rfl⟩
  · simp [legal, guard, leftPair]
  · simp [legal, link, leftPair, rightPair]

private theorem spine_exists_lca {n : ℕ} [DecidableEq X] (order : X ≃ Fin n) (p : Pair X)
    (legalPair : legal p) : ∃ v, leastAt (spineModel order) p v := by
  obtain ⟨lo, hi⟩ := legalPair
  have shape : p.card = 1 ∨ p.card = 2 := by omega
  rcases shape with one | two
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    refine ⟨(spineModel order).leaf x, ?_, ?_⟩
    · intro y hy
      have eq := mem_singleton.mp hy
      subst y
      exact (spineModel order).refl _
    · exact fun w bounds => bounds x (mem_singleton_self _)
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
    exact ⟨firstNode order ne, spine_lca order ne⟩

private theorem split_to_spine [Fintype V] {arcs : Finset (V × V)} {s : Table (Taxon V)}
    (sub : s ⊆ encode arcs) (ok : acyclic (splitEdges s)) :
    ∃ o : Taxon V ≃ Fin (Fintype.card (Taxon V)), realizes (spineModel o) s := by
  obtain ⟨rank,inj,edgeOrder⟩ := rank_of_acyclic ok
  obtain ⟨o,order⟩ := descending_order (key rank) (key_injective inj)
  have aAnchor (i : V) : (o (a i)).val < (o anchor).val := order _ _ (by simp [key])
  have bAnchor (i : V) : (o (b i)).val < (o anchor).val := order _ _ (by simp [key])
  have bBeforeC (i : V) : (o (b i)).val < (o (c i)).val := order _ _ (by simp [key])
  have validSubset := encoded_legal sub
  refine ⟨o,validSubset, ?_, ?_⟩
  · intro p hp
    apply spine_exists_lca
    rcases hp with eq | ⟨e,he,left | right⟩
    · simp [legal,eq]
    · rw [left]
      exact (validSubset e he).1
    · rw [right]
      exact (validSubset e he).2
  · intro e he u v hu hv
    refine ⟨fun cycle => (impossible_return sub he cycle).elim, fun _ => ?_⟩
    rcases encoded_kind (sub he) with ⟨i,rfl⟩ | ⟨⟨i,j⟩,_,rfl⟩
    · have edge : splitEdges s (i,false) (i,true) := Or.inl ⟨rfl,rfl,he⟩
      have rankLt := edgeOrder _ _ edge
      have earlier : (o (a i)).val < (o (b i)).val := order _ _ (by simp only [key]; omega)
      have leftNe : b i ≠ c i := by simp
      have rightNe : anchor ≠ a i := by simp
      rw [leastAt_unique hu (spine_lca o leftNe), leastAt_unique hv (spine_lca o rightNe)]
      apply spine_order
      simpa [Nat.min_eq_right (aAnchor i).le, Nat.min_eq_left (bBeforeC i).le] using earlier
    · have edge : splitEdges s (i,true) (j,false) := Or.inr ⟨rfl,rfl,he⟩
      have rankLt := edgeOrder _ _ edge
      have earlier : (o (b j)).val < (o (a i)).val := order _ _ (by simp only [key]; omega)
      have leftNe : anchor ≠ a i := by simp
      have rightNe : anchor ≠ b j := by simp
      rw [leastAt_unique hu (spine_lca o leftNe), leastAt_unique hv (spine_lca o rightNe)]
      apply spine_order
      simpa [Nat.min_eq_right (aAnchor i).le, Nat.min_eq_right (bAnchor j).le] using earlier

theorem split_criterion {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (s : Table (Taxon V)) (sub : s ⊆ encode arcs) :
    feasible s ↔ acyclic (splitEdges s) := by
  refine ⟨split_necessary arcs s sub, ?_⟩
  intro ok
  obtain ⟨o,witness⟩ := split_to_spine sub ok
  exact ⟨spineModel o,witness⟩

private theorem left_injective : Function.Injective (leftPair (V := V)) := by
  intro i j equal
  have present : a i ∈ leftPair i := by simp [leftPair]
  have other : a i ∈ leftPair j := equal ▸ present
  simpa [leftPair] using other

private theorem right_injective : Function.Injective (rightPair (V := V)) := by
  intro i j equal
  have present : b i ∈ rightPair i := by simp [rightPair]
  have other : b i ∈ rightPair j := equal ▸ present
  simpa [rightPair] using other

private theorem guard_injective : Function.Injective (guard (V := V)) :=
  fun _ _ equal => left_injective (congrArg Prod.snd equal)

private theorem link_injective : Function.Injective (link (V := V)) := by
  intro i j equal
  exact Prod.ext (left_injective (congrArg Prod.fst equal)) (right_injective (congrArg Prod.snd equal))

private theorem guard_link_distinct (i : V) (arc : V × V) : guard i ≠ link arc := by
  intro equal
  have inLink : anchor ∈ (link arc).1 := by simp [link,leftPair]
  have inGuard : anchor ∈ (guard i).1 := equal ▸ inLink
  simp [guard] at inGuard

private theorem guard_image_disjoint (guards : Finset V) (arcs : Finset (V × V)) :
    Disjoint (guards.image guard) (arcs.image link) := by
  refine disjoint_left.mpr ?_
  intro e hg hl
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  obtain ⟨arc,_,eq⟩ := mem_image.mp hl
  exact guard_link_distinct i arc eq.symm

private theorem masked_card (retained : Finset V) (arcs : Finset (V × V)) :
    (retained.image guard ∪ arcs.image link).card = retained.card + arcs.card := by
  rw [card_union_of_disjoint (guard_image_disjoint retained arcs),
    card_image_of_injective _ guard_injective, card_image_of_injective _ link_injective]

private noncomputable def omissions [Fintype V] (arcs : Finset (V × V))
    (s : Table (Taxon V)) : Finset V := by
  classical
  exact (univ.filter (fun i => guard i ∉ s)) ∪
    ((arcs.filter (fun arc => link arc ∉ s)).image Prod.fst)

private theorem omissions_card [Fintype V] (arcs : Finset (V × V)) (s : Table (Taxon V)) :
    (omissions arcs s).card ≤ (encode arcs \ s).card := by
  classical
  let gs := (univ : Finset V).filter (fun i => guard i ∉ s)
  let es := arcs.filter (fun arc => link arc ∉ s)
  have lost : gs.image guard ∪ es.image link = encode arcs \ s := by
    ext e
    simp only [gs,es,encode,mem_union,mem_image,mem_filter,mem_univ,true_and,mem_sdiff]
    aesop
  calc
    (omissions arcs s).card ≤ gs.card + (es.image Prod.fst).card := card_union_le _ _
    _ ≤ gs.card + es.card := Nat.add_le_add_left card_image_le _
    _ = (encode arcs \ s).card := by rw [← lost, masked_card]

private theorem omissions_feedback [Fintype V] {arcs : Finset (V × V)} {s : Table (Taxon V)}
    (ok : acyclic (splitEdges s)) : feedback arcs (omissions arcs s) := by
  classical
  intro i cycle
  have lift {x y : V} (path : TransGen
      (fun p q => (p,q) ∈ arcs ∧ p ∉ omissions arcs s ∧ q ∉ omissions arcs s) x y) :
      TransGen (splitEdges s) (x,false) (y,false) := by
    apply path.lift' (fun i => (i,false))
    intro p q edge
    obtain ⟨observed,keep,_⟩ := edge
    have liveGuard : guard p ∈ s := by
      by_contra missed
      exact keep (mem_union_left _ (mem_filter.mpr ⟨mem_univ p,missed⟩))
    have liveArc : link (p,q) ∈ s := by
      by_contra missed
      exact keep (mem_union_right _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨observed,missed⟩)))
    have gStep : splitEdges s (p,false) (p,true) := Or.inl ⟨rfl,rfl,liveGuard⟩
    have aStep : splitEdges s (p,true) (q,false) := Or.inr ⟨rfl,rfl,liveArc⟩
    exact (TransGen.single gStep).tail aStep
  exact ok (i,false) (lift cycle)

private theorem encoded_feedback {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (s : Table (Taxon V)) (sub : s ⊆ encode arcs)
    (feas : feasible s) :
    ∃ f : Finset V, feedback arcs f ∧ f.card + s.card ≤ (encode arcs).card := by
  have size := omissions_card arcs s
  rw [card_sdiff_of_subset sub] at size
  exact ⟨omissions arcs s, omissions_feedback ((split_criterion arcs s sub).mp feas),
    Nat.add_le_of_le_sub (card_le_card sub) size⟩

private theorem guarded_acyclic [Fintype V] {arcs : Finset (V × V)} {f : Finset V}
    (cut : feedback arcs f) : acyclic
      (splitEdges (((univ : Finset V) \ f).image guard ∪ arcs.image link)) := by
  classical
  obtain ⟨rank,_,topological⟩ := rank_of_acyclic cut
  let bound := (univ : Finset V).sup rank
  have limited (i : V) : rank i ≤ bound := le_sup (f := rank) (mem_univ i)
  let score (z : V × Bool) :=
    if z.1 ∈ f then (if z.2 then 0 else 2*bound+3)
    else 2*rank z.1 + (if z.2 then 2 else 1)
  have increases {u v : V × Bool}
      (edge : splitEdges (((univ : Finset V) \ f).image guard ∪ arcs.image link) u v) :
      score u < score v := by
    rcases u with ⟨i,k⟩
    rcases v with ⟨j,l⟩
    rcases edge with ⟨rfl,h,seen⟩ | ⟨rfl,rfl,seen⟩
    · cases h
      have survives : i ∉ f := by
        rcases mem_union.mp seen with hg | hl
        · obtain ⟨u,hu,eq⟩ := mem_image.mp hg
          have equal := guard_injective eq
          subst u
          exact (mem_sdiff.mp hu).2
        · obtain ⟨arc,_,eq⟩ := mem_image.mp hl
          exact (guard_link_distinct i arc eq.symm).elim
      simp [score,survives]
    · have arc : (i,j) ∈ arcs := by
        rcases mem_union.mp seen with hg | hl
        · obtain ⟨u,_,eq⟩ := mem_image.mp hg
          exact (guard_link_distinct u (i,j) eq).elim
        · obtain ⟨arc,h,eq⟩ := mem_image.mp hl
          rwa [← link_injective eq]
      by_cases hi : i ∈ f <;> by_cases hj : j ∈ f <;>
        simp [score,hi,hj]
      · have hi' := limited i
        omega
      · have increase := topological i j ⟨arc,hi,hj⟩
        omega
  have strict {x y : V × Bool}
      (path : TransGen (splitEdges (((univ : Finset V) \ f).image guard ∪ arcs.image link)) x y) :
      score x < score y := by
    induction path with
    | single edge => exact increases edge
    | tail _ edge ih => exact ih.trans (increases edge)
  exact fun i cycle => (Nat.lt_irrefl (score i)) (strict cycle)

theorem feedback_threshold {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (t : ℕ) :
    (∃ s : Table (Taxon V), s ⊆ encode arcs ∧ feasible s ∧ (encode arcs).card ≤ s.card + t) ↔
      ∃ f : Finset V, feedback arcs f ∧ f.card ≤ t := by
  constructor
  · rintro ⟨s, sub, feasibleSubset, budget⟩
    obtain ⟨f, cut, card⟩ := encoded_feedback arcs s sub feasibleSubset
    exact ⟨f,cut,by omega⟩
  · rintro ⟨f, cut, budget⟩
    classical
    let remaining := (univ : Finset V) \ f
    let s := remaining.image guard ∪ arcs.image link
    have sub : s ⊆ encode arcs :=
      union_subset_union (image_subset_image (sdiff_subset : remaining ⊆ univ)) Subset.rfl
    refine ⟨s, sub, (split_criterion arcs s sub).mpr (guarded_acyclic cut), ?_⟩
    change ((univ : Finset V).image guard ∪ arcs.image link).card ≤
      (remaining.image guard ∪ arcs.image link).card + t
    rw [masked_card, masked_card, show remaining.card = (univ : Finset V).card - f.card
      from card_sdiff_of_subset (subset_univ f)]
    have le := card_le_card (subset_univ f)
    omega

theorem bidirected_feedback_iff {V : Type} [DecidableEq V] (edges : Finset (V × V))
    (f : Finset V) : feedback (bidirect edges) f ↔ cover edges f := by
  constructor
  · intro noCycle e he
    by_contra! missed
    have forward : (e.1,e.2) ∈ bidirect edges := mem_union_left _ he
    have backward : (e.2,e.1) ∈ bidirect edges :=
      mem_union_right _ (mem_image_of_mem Prod.swap he)
    exact noCycle _ ((TransGen.single ⟨forward,missed.1,missed.2⟩).tail
      ⟨backward,missed.2,missed.1⟩)
  · intro coverAll
    have impossible {i j : V}
        (path : TransGen (fun i j => (i,j) ∈ bidirect edges ∧ i ∉ f ∧ j ∉ f) i j) : False := by
      induction path with
      | single one =>
        obtain ⟨h,p,q⟩ := one
        rcases mem_union.mp h with raw | rev
        · exact (coverAll _ raw).elim p q
        · obtain ⟨e,he,eq⟩ := mem_image.mp rev
          obtain ⟨x,y⟩ := e
          change (y,x) = _ at eq
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact (coverAll _ he).elim q p
      | tail _ _ ih => exact ih
    exact fun _ cycle => impossible cycle

theorem cover_budget_iff {V : Type} [Fintype V] [DecidableEq V] (edges : Finset (V × V)) (t : ℕ) :
    (∃ s : Table (Taxon V), s ⊆ encode (bidirect edges) ∧ feasible s ∧
      (encode (bidirect edges)).card ≤ s.card + t) ↔
      ∃ c : Finset V, cover edges c ∧ c.card ≤ t := by
  rw [feedback_threshold]
  simp_rw [bidirected_feedback_iff]

theorem cover_transfer {V : Type} [Fintype V] [DecidableEq V] (edges : Finset (V × V))
    (s : Table (Taxon V)) (sub : s ⊆ encode (bidirect edges)) (ok : feasible s) :
    ∃ c : Finset V, cover edges c ∧ c.card + s.card ≤ (encode (bidirect edges)).card := by
  obtain ⟨c,cut,card⟩ := encoded_feedback (bidirect edges) s sub ok
  exact ⟨c,(bidirected_feedback_iff edges c).mp cut,card⟩

theorem order_event_fraction {X : Type} [DecidableEq X] (p q : Pair X)
    (leftSize : p.card ≤ 2) (rightSize : q.card = 2) (distinct : p ≠ q) :
    (p ∪ q).card ≤ 3 * (q \ p).card := by
  have missing : (q \ p).Nonempty := by
    by_contra no
    have sub : q ⊆ p := by
      intro x xq
      by_contra xp
      exact no ⟨x,mem_sdiff.mpr ⟨xq,xp⟩⟩
    have eq : q = p := eq_of_subset_of_card_le sub (by omega)
    exact distinct eq.symm
  have union : p ∪ (q \ p) = p ∪ q := by
    ext x
    simp
  have two := card_union_le p (q \ p)
  rw [union] at two
  have pos := card_pos.mpr missing
  omega

end LcaSubset
