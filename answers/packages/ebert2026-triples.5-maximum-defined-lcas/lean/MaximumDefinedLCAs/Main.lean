import MaximumDefinedLCAs.Defs

open MaximumDefinedLCAs

namespace MaximumDefinedLCAsChallenge

private theorem below_antisymm {X : Type} {N : Network X} (hN : N.valid)
    {v u : Fin N.vertices} (huv : N.below v u) (hvu : N.below u v) : v = u := by
  rcases huv.cases_tail with h | ⟨w, hw, hv⟩
  · exact h
  · exact False.elim (hN.1 w v hv (hvu.trans hw))

private theorem below_leaf {X : Type} {N : Network X} (hN : N.valid)
    {x : X} {v : Fin N.vertices} (hv : N.below v (N.leaf x)) : v = N.leaf x := by
  rcases hv.cases_head with h | ⟨u, hu, _⟩
  · exact h.symm
  · have leaf := (hN.2.2.1 (N.leaf x)).2 ⟨x, rfl⟩
    exact False.elim (leaf u hu)

private theorem uniqueAt_least {X : Type} (N : Network X) (hN : N.valid)
    (p : Pair X) {v u : Fin N.vertices} (hv : N.uniqueAt p v)
    (hu : N.commonAncestor p u) : N.below v u := by
  classical
  let : LE (Fin N.vertices) := ⟨N.below⟩
  let : IsTrans (Fin N.vertices) (· ≤ ·) :=
    ⟨fun _ _ _ a b => Relation.ReflTransGen.trans b a⟩
  let pool := Finset.univ.filter (fun w => N.commonAncestor p w ∧ N.below w u)
  have hpool : pool.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, .refl⟩⟩
  obtain ⟨w, h⟩ := Finset.exists_minimal hpool
  have hw := (Finset.mem_filter.mp h.1).2
  have hlca : N.isLca p w := by
    refine ⟨hw.1, fun z hz hzw => ?_⟩
    have hzpool : z ∈ pool := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz,
        Relation.ReflTransGen.trans hw.2 hzw⟩
    exact below_antisymm hN hzw (h.2 hzpool hzw)
  rw [← hv.2 w hlca]
  exact hw.2

private theorem selected_support {X : Type} [DecidableEq X]
    (I : Instance X) (S : Finset (Pair X)) (selected : I.requiredPairs ⊆ S)
    (t : Triple X) (ht : t ∈ I.required) :
    t.support I.anchored ⊆ S :=
  fun _ hp => selected (Finset.mem_biUnion.mpr ⟨t, ht, hp⟩)

private theorem pair_symbol_mem {X : Type} [DecidableEq X]
    (t : Triple X) (anchored : Bool) :
    pair t.x t.y ∈ t.support anchored ∧ pair t.x t.z ∈ t.support anchored ∧
      (anchored = false → pair t.y t.z ∈ t.support anchored) := by
  cases anchored <;> simp [Triple.support]

theorem agreement_implies_admissible (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (S : Finset (Pair X)) (selected : I.requiredPairs ⊆ S)
    (N : Network X) (hN : N.valid) (agree : N.agrees I)
    (hUnique : ∀ p ∈ S, N.uniquePair p) : Admissible I S := by
  classical
  choose vertex hv using fun p : {p // p ∈ S} => hUnique p.val p.property
  let map : Symbol X → Fin N.vertices
    | .inl x => N.leaf x
    | .inr p => if h : p ∈ S then vertex ⟨p, h⟩ else N.leaf (Classical.ofNonempty)
  let r : Symbol X → Symbol X → Prop := fun p q => N.below (map p) (map q)
  have hVertex (p : Pair X) (hp : p ∈ S) : N.uniqueAt p (map (.inr p)) := by
    simpa [map, hp] using hv ⟨p, hp⟩
  have hSame (p : Pair X) (hp : p ∈ S) {v : Fin N.vertices} (ht : N.uniqueAt p v) :
      map (.inr p) = v := ht.2 _ (hVertex p hp).1
  have hr : Closed I S r := by
    refine ⟨fun _ => .refl, fun _ _ _ h1 h2 => h2.trans h1, ?_, ?_, ?_, ?_⟩
    · intro p hp x hx
      exact (hVertex p hp).1.1 x hx
    · intro p hp q _ hc
      exact uniqueAt_least N hN p (hVertex p hp) hc
    · intro t ht
      have hs := selected_support I S selected t ht
      have hm := pair_symbol_mem t I.anchored
      obtain ⟨v, u, hp, hq, hbelow, _, hthird⟩ := agree.1 t ht
      dsimp only
      unfold r
      rw [hSame _ (hs hm.1) hp, hSame _ (hs hm.2.1) hq]
      refine ⟨hbelow, ?_⟩
      rcases hthird with h | h
      · exact Or.inl h
      · by_cases anchored : I.anchored = true
        · exact Or.inl anchored
        · have ha : I.anchored = false := Bool.eq_false_iff.mpr anchored
          rw [hSame _ (hs (hm.2.2 ha)) h]
          exact Or.inr ⟨.refl, .refl⟩
    · intro t ht hs
      dsimp only
      intro hbelow hmatch
      have hm := pair_symbol_mem t I.anchored
      have hp := hVertex _ (hs hm.1)
      have hq := hVertex _ (hs hm.2.1)
      have hthird : I.anchored = true ∨
          N.uniqueAt (pair t.y t.z) (map (.inr (pair t.x t.z))) := by
        rcases hmatch with h | ⟨h₁, h₂⟩
        · exact Or.inl h
        · by_cases anchored : I.anchored = true
          · exact Or.inl anchored
          · have ha : I.anchored = false := Bool.eq_false_iff.mpr anchored
            have eq := below_antisymm hN h₁ h₂
            exact Or.inr (eq ▸ hVertex _ (hs (hm.2.2 ha)))
      by_contra hreverse
      have hne : map (.inr (pair t.x t.y)) ≠ map (.inr (pair t.x t.z)) := by
        intro e
        apply hreverse
        unfold r
        rw [e]
        exact .refl
      exact agree.2 t ht ⟨_, _, hp, hq, hbelow, hne, hthird⟩
  constructor
  · intro x y hxy hforced
    exact hxy (N.injectiveLeaf (below_leaf hN (hforced r hr)))
  · intro t ht hforced
    have hs := selected_support I S selected t ht
    have hm := pair_symbol_mem t I.anchored
    obtain ⟨v, u, hp, hq, hbelow, hne, _⟩ := agree.1 t ht
    have hreverse := hforced r hr
    unfold r at hreverse
    rw [hSame _ (hs hm.1) hp, hSame _ (hs hm.2.1) hq] at hreverse
    exact hne (below_antisymm hN hbelow hreverse)

private theorem feasible_down {X : Type} [Fintype X] [DecidableEq X]
    (I : Instance X) {U V : Finset (Pair X)} (hsub : U ⊆ V) (h : Feasible I V) :
    Feasible I U := by
  obtain ⟨N, hN, hA, hs⟩ := h
  refine ⟨N, hN, hA, fun p hp => hs p ?_⟩
  rcases Finset.mem_union.mp hp with h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (hsub h)

theorem omissions_hit_conflicts (X : Type) [Fintype X] [DecidableEq X]
    (I : Instance X) (D : Finset (Pair X))
    (_optional : D ⊆ I.optionalPairs) :
    Feasible I (I.optionalPairs \ D) ↔
      ∀ C, Conflict I C → ∃ p ∈ D, p ∈ C := by
  classical
  constructor
  · intro hf C ⟨hsub, hn, _⟩
    by_contra h
    have hretain : C ⊆ I.optionalPairs \ D := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨hsub hp, fun hd => h ⟨p, hd, hp⟩⟩
    exact hn (feasible_down I hretain hf)
  · intro hhit
    by_contra hinfeasible
    let bad := (I.optionalPairs \ D).powerset.filter (fun C => ¬ Feasible I C)
    have hbad : bad.Nonempty :=
      ⟨I.optionalPairs \ D, by simp [bad, hinfeasible]⟩
    obtain ⟨C, hC, hm⟩ := Finset.exists_min_image bad Finset.card hbad
    obtain ⟨hsub, hn⟩ := Finset.mem_filter.mp hC
    have hsub' := Finset.mem_powerset.mp hsub
    have hc : Conflict I C := by
      refine ⟨hsub'.trans Finset.sdiff_subset, hn, fun U hU => ?_⟩
      by_contra hFalse
      have hUbad : U ∈ bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hU.subset.trans hsub'), hFalse⟩
      exact (not_lt_of_ge (hm U hUbad)) (Finset.card_lt_card hU)
    obtain ⟨p, hD, hp⟩ := hhit C hc
    exact (Finset.mem_sdiff.mp (hsub' hp)).2 hD

private theorem pair_comm {X : Type} [DecidableEq X] (x y : X) :
    pair x y = pair y x := by
  ext z
  simp [pair, or_comm]

private theorem uniqueAt_same {X : Type} {N : Network X} {p : Pair X}
    {u v : Fin N.vertices} (hu : N.uniqueAt p u) (hv : N.uniqueAt p v) :
    u = v := (hu.2 v hv.1).symm

private theorem Network.pairAncestor {X : Type} [DecidableEq X] (N : Network X)
    {a b : X} {u : Fin N.vertices} (ha : N.below (N.leaf a) u)
    (hb : N.below (N.leaf b) u) : N.commonAncestor (pair a b) u := by
  intro z hz
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ha
  · exact hb

private theorem Network.bothAnchors {X : Type} [DecidableEq X] (N : Network X)
    (hN : N.valid) (t : Triple X) (h1 : N.displays true t)
    (h2 : N.displays true t.swap) : N.displays false t := by
  obtain ⟨v, u, hv, hu, hbelow, hne, _⟩ := h1
  obtain ⟨w, s, hw, hs, hother, _, _⟩ := h2
  change N.uniqueAt (pair t.y t.x) w at hw
  rw [pair_comm t.y t.x] at hw
  have eq := uniqueAt_same hw hv
  subst w
  have hvx := hv.1.1 t.x (by simp [pair])
  have hvy := hv.1.1 t.y (by simp [pair])
  have huz := hu.1.1 t.z (by simp [pair])
  have hsz := hs.1.1 t.z (by simp [Triple.swap, pair])
  have huCommon : N.commonAncestor (pair t.y t.z) u :=
    Network.pairAncestor N (hbelow.trans hvy) huz
  have hsCommon : N.commonAncestor (pair t.x t.z) s :=
    Network.pairAncestor N (hother.trans hvx) hsz
  have he := below_antisymm hN (uniqueAt_least N hN _ hu hsCommon)
    (uniqueAt_least N hN _ hs huCommon)
  exact ⟨v, u, hv, hu, hbelow, hne, Or.inr (he.symm ▸ hs)⟩

private theorem gadget_required_display {m : ℕ} (E : Edges m) (anchored : Bool)
    (N : Network (GadgetLeaf m)) (hN : N.valid)
    (agree : N.agrees (reduction E anchored)) (t : Triple (GadgetLeaf m))
    (ht : t ∈ (reduction E false).required) : N.displays false t := by
  cases anchored
  · exact agree.1 t ht
  · have hreq : (reduction E true).required =
        (reduction E false).required ∪ (reduction E false).required.image Triple.swap := rfl
    have h1 := agree.1 t (hreq ▸ Finset.mem_union_left _ ht)
    have h2 := agree.1 t.swap (hreq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
    exact Network.bothAnchors N hN t h1 h2

private theorem display_rooted_third {X : Type} [DecidableEq X] {N : Network X}
    {a b c : X} (h : N.displays false ⟨a, b, c⟩) :
    ∃ u v, N.uniqueAt (pair a b) v ∧ N.uniqueAt (pair a c) u ∧
      N.uniqueAt (pair b c) u ∧ N.below v u ∧ v ≠ u := by
  obtain ⟨v, u, hv, hu, hbelow, hne, h | h⟩ := h
  · cases h
  · exact ⟨u, v, hv, hu, h, hbelow, hne⟩

private theorem gadget_local {m : ℕ} (E : Edges m) (i : Fin m) :
    ∀ t ∈ ({⟨GadgetLeaf.x, .b, .z i⟩, ⟨.v i, .c i, .z i⟩, ⟨.b, .c i, .z i⟩,
      ⟨.v i, .d i, .b⟩, ⟨.z i, .d i, .b⟩} : Finset (Triple (GadgetLeaf m))),
      t ∈ (reduction E false).required := by
  intro t ht
  simp only [reduction, Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl ⟨i, Finset.mem_univ _, ht⟩)

private theorem gadget_adjacent {m : ℕ} (E : Edges m) (i j : Fin m)
    (hij : i.val + 1 = j.val) :
    ⟨GadgetLeaf.x, .z i, .z j⟩ ∈ (reduction E false).required := by
  simp only [reduction, Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inl (Or.inr ⟨(i, j), ⟨Finset.mem_univ _, hij⟩, rfl⟩)

private theorem gadget_edge {m : ℕ} (E : Edges m) (i j : Fin m) (he : (i, j) ∈ E) :
    ∀ t ∈ ({⟨GadgetLeaf.v i, .z i, .v j⟩, ⟨.z i, .b, .v j⟩} :
      Finset (Triple (GadgetLeaf m))), t ∈ (reduction E false).required := by
  intro t ht
  simp only [reduction, Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨(i, j), he, ht⟩

private theorem gadget_lcas {m : ℕ} (E : Edges m) (anchored : Bool)
    (N : Network (GadgetLeaf m)) (hN : N.valid)
    (agree : N.agrees (reduction E anchored)) (i : Fin m) :
    ∃ a, N.uniqueAt (pair .x (.z i)) a ∧ N.uniqueAt (pair .b (.z i)) a ∧
      N.uniqueAt (pair (.v i) (.z i)) a ∧ N.uniqueAt (pair .b (.v i)) a := by
  have display t ht := display_rooted_third (gadget_required_display E anchored N hN agree t ht)
  obtain ⟨a, _, _, hxz, hbz, _, _⟩ := display _ (gadget_local E i ⟨.x, .b, .z i⟩ (by simp))
  obtain ⟨a', _, _, hvz, hcz, _, _⟩ := display _ (gadget_local E i ⟨.v i, .c i, .z i⟩ (by simp))
  obtain ⟨a'', _, _, hbz', hcz', _, _⟩ := display _ (gadget_local E i ⟨.b, .c i, .z i⟩ (by simp))
  have eq1 := uniqueAt_same hbz hbz'
  have eq2 := uniqueAt_same hcz hcz'
  obtain ⟨u, _, _, hvb, hdb, _, _⟩ := display _ (gadget_local E i ⟨.v i, .d i, .b⟩ (by simp))
  obtain ⟨u', _, _, hzb, hdb', _, _⟩ := display _ (gadget_local E i ⟨.z i, .d i, .b⟩ (by simp))
  change N.uniqueAt (pair (.z i) .b) u' at hzb
  rw [pair_comm (GadgetLeaf.z i) GadgetLeaf.b] at hzb
  have eq3 := uniqueAt_same hdb hdb'
  have eq4 := uniqueAt_same hbz hzb
  refine ⟨a, hxz, hbz, ?_, ?_⟩
  · rwa [eq1, ← eq2]
  · rw [eq4, ← eq3, pair_comm GadgetLeaf.b (.v i)]
    exact hvb

private theorem strict_chain {m : ℕ} {X : Type} (N : Network X) (hN : N.valid)
    (A : Fin m → Fin N.vertices)
    (adj : ∀ i j : Fin m, i.val + 1 = j.val → N.below (A i) (A j) ∧ A i ≠ A j)
    (i j : Fin m) (hij : i < j) : N.below (A i) (A j) ∧ A i ≠ A j := by
  have go (k : ℕ) : ∀ j : Fin m, j.val = k → i < j →
      N.below (A i) (A j) ∧ A i ≠ A j := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hk hj
      have hj0 : 0 < j.val := Nat.zero_lt_of_lt hj
      let prior : Fin m := ⟨j.val - 1, by omega⟩
      have hh : prior.val + 1 = j.val := by dsimp [prior]; omega
      obtain ⟨hbelow, hne⟩ := adj prior j hh
      by_cases he : i = prior
      · simpa [he] using adj prior j hh
      have hip : i < prior := by
        have hv : i.val ≠ prior.val := fun hv => he (Fin.ext hv)
        change i.val < prior.val
        exact Nat.lt_of_le_of_ne (by have := hj; omega) hv
      have hpk : prior.val < k := by omega
      obtain ⟨hi, _⟩ := ih prior.val hpk prior rfl hip
      refine ⟨hbelow.trans hi, fun eq => hne ?_⟩
      exact below_antisymm hN hbelow (eq ▸ hi)
  exact go j.val j rfl hij

theorem reduction_forces_cover (m : ℕ) (E : Edges m) (ordered : ∀ e ∈ E, e.1 < e.2)
    (anchored : Bool) (N : Network (GadgetLeaf m))
    (hN : N.valid) (agree : N.agrees (reduction E anchored)) :
    ∃ C : Finset (Fin m), Covers E C ∧
      ∀ i, (i ∈ C ↔ pair GadgetLeaf.x (.v i) ∈ N.ambiguous) := by
  classical
  choose A axz abz avz abv using gadget_lcas E anchored N hN agree
  have adj (i j : Fin m) (hij : i.val + 1 = j.val) :
      N.below (A i) (A j) ∧ A i ≠ A j := by
    obtain ⟨u, v, hv, hu, _, hb, hn⟩ := display_rooted_third
      (gadget_required_display E anchored N hN agree _ (gadget_adjacent E i j hij))
    have e1 := uniqueAt_same (axz i) hv
    have e2 := uniqueAt_same (axz j) hu
    simpa [e1, e2] using And.intro hb hn
  have local_forbidden (i : Fin m) (v : Fin N.vertices)
      (hv : N.uniqueAt (pair .x (.v i)) v) : v = A i := by
    have hc : N.commonAncestor (pair .x (.v i)) (A i) :=
      Network.pairAncestor N ((axz i).1.1 _ (by simp [pair])) ((avz i).1.1 _ (by simp [pair]))
    have hb := uniqueAt_least N hN _ hv hc
    by_contra hn
    have hf : ⟨GadgetLeaf.x, .v i, .z i⟩ ∈ (reduction E anchored).forbidden := by
      simp only [reduction, Finset.mem_union]
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact agree.2 _ hf ⟨v, A i, hv, axz i, hb, hn, Or.inr (avz i)⟩
  let cover := Finset.univ.filter (fun i => pair GadgetLeaf.x (.v i) ∈ N.ambiguous)
  refine ⟨cover, ?_, by simp [cover]⟩
  intro e he
  rcases e with ⟨i, j⟩
  by_contra nc
  simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at nc
  have unique (i : Fin m) (h : pair GadgetLeaf.x (.v i) ∉ N.ambiguous) :
      N.uniqueAt (pair .x (.v i)) (A i) := by
    have hp : pair GadgetLeaf.x (.v i) ∈ leafPairs (GadgetLeaf m) := by
      simp [leafPairs, Finset.mem_powersetCard, pair]
    have hu : N.uniquePair (pair .x (.v i)) := by simpa [Network.ambiguous, hp] using h
    obtain ⟨u, hu⟩ := hu
    rwa [← local_forbidden i u hu]
  obtain ⟨q, _, _, hzv, hbv, _, _⟩ := display_rooted_third
    (gadget_required_display E anchored N hN agree ⟨.z i, .b, .v j⟩
      (gadget_edge E i j he _ (by simp)))
  obtain ⟨q', _, _, hvv, hzv', _, _⟩ := display_rooted_third
    (gadget_required_display E anchored N hN agree ⟨.v i, .z i, .v j⟩
      (gadget_edge E i j he _ (by simp)))
  have eq1 := uniqueAt_same (abv j) hbv
  have eq2 := uniqueAt_same hzv hzv'
  have hthird : N.uniqueAt (pair (.v i) (.v j)) (A j) := by rwa [eq1, eq2]
  have hf : ⟨GadgetLeaf.x, .v i, .v j⟩ ∈ (reduction E anchored).forbidden := by
    simp only [reduction, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem _ he)
  obtain ⟨hbelow, hne⟩ := strict_chain N hN A adj i j (ordered (i, j) he)
  exact agree.2 _ hf ⟨A i, A j, unique i nc.1, unique j nc.2, hbelow, hne, Or.inr hthird⟩

theorem network_budget_implies_cover (m : ℕ) (E : Edges m)
    (ordered : ∀ e ∈ E, e.1 < e.2) (anchored : Bool) (k : ℕ)
    (witness : ∃ N : Network (GadgetLeaf m), N.valid ∧ N.agrees (reduction E anchored) ∧
      N.ambiguous.card ≤ k) :
    ∃ C : Finset (Fin m), Covers E C ∧ C.card ≤ k := by
  obtain ⟨N, hN, ha, hk⟩ := witness
  obtain ⟨C, hc, hmap⟩ := reduction_forces_cover m E ordered anchored N hN ha
  have hcSize : C.card ≤ N.ambiguous.card := by
    apply Finset.card_le_card_of_injOn (fun i => pair GadgetLeaf.x (.v i))
      (fun i hi => (hmap i).mp hi)
    intro i _ j _ hh
    change pair GadgetLeaf.x (.v i) = pair GadgetLeaf.x (.v j) at hh
    have hmem : GadgetLeaf.v i ∈ pair GadgetLeaf.x (.v j) := by
      rw [← hh]
      simp [pair]
    simpa [pair] using hmem
  exact ⟨C, hc, hcSize.trans hk⟩

end MaximumDefinedLCAsChallenge
