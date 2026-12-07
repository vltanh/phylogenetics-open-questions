module

public import GusfieldNamedPaths.Defs

@[expose] public section

open GusfieldNamedPaths SimpleGraph

namespace GusfieldNamedPathsChallenge

private theorem augmented_card {n m : ℕ} (o : Observation n m) (a b : Bool) :
    (augmented o a b).card = o.events.card + 2 := by
  have hr : marker o.right b ∉ o.events.map originalRow := by
    simp [marker, originalRow]
  have hl : marker o.left a ∉ insert (marker o.right b) (o.events.map originalRow) := by
    simp [marker, originalRow, o.distinct]
  simp [augmented, Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hr]

theorem sparse_size {n m : ℕ} (data : List (Observation n m)) :
    (encode data).length = n + 3 * data.length ∧
    ((encode data).map Finset.card).sum =
      2 * n + 3 * (data.map fun o => o.events.card).sum + 6 * data.length := by
  have hpairs : ((List.ofFn fun i : Fin n => ({marker (m := m) i false,
      marker i true} : Finset (Row n m))).map Finset.card).sum = 2 * n := by
    rw [List.map_ofFn]
    have heq : Finset.card ∘ (fun i : Fin n => ({marker (m := m) i false,
        marker i true} : Finset (Row n m))) = fun _ => 2 := by
      funext i
      have hn : marker (m := m) i false ≠ marker i true := by simp [marker]
      simp [Finset.card_insert_of_notMem, hn]
    simp [heq, List.ofFn_const, Nat.mul_comm]
  have hcols : (data.flatMap fun o =>
      [augmented o false false, augmented o true false, augmented o false true]).length =
      3 * data.length := by
    induction data with
    | nil => simp
    | cons o data ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  have hsum : ((data.flatMap fun o =>
      [augmented o false false, augmented o true false, augmented o false true]).map Finset.card).sum =
      3 * (data.map fun o => o.events.card).sum + 6 * data.length := by
    clear hcols
    induction data with
    | nil => simp
    | cons o data ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, augmented_card, ih, List.length_cons]
      omega
  constructor
  · simp [encode, hcols]
  · simp only [encode, List.map_append, List.sum_append, hpairs, hsum]
    omega

private theorem path_crosses_iff {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    {u v a b : V} {p : G.Walk u v} (hp : p.IsPath) :
    s(a, b) ∈ p.edges ↔ ¬ (G.deleteEdges {s(a, b)}).Reachable u v := by
  classical
  refine ⟨?_, p.mem_edges_of_not_reachable_deleteEdges⟩
  intro hm hreach
  obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hreach
  have h := (tree.existsUnique_path u v).unique hp q.toPath.property
  exact hq (Walk.edges_toPath_subset_edges q (h ▸ hm))

private theorem endpoint_of_single_incident_edge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {x y u : V} {p : G.Walk x y}
    (hp : p.IsPath) (hu : u ∈ p.support) (e : Sym2 V)
    (honly : ∀ f ∈ p.edges, u ∈ f → f = e) : u = x ∨ u = y := by
  by_contra! h
  have hleft : ¬ (p.takeUntil u hu).Nil := Walk.not_nil_of_ne h.1.symm
  have hright : ¬ (p.dropUntil u hu).Nil := Walk.not_nil_of_ne h.2
  obtain ⟨f, hf, huf⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hleft).mp
    (Walk.end_mem_support _)
  obtain ⟨g, hg, hug⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hright).mp
    (Walk.start_mem_support _)
  have hfe := honly f (p.edges_takeUntil_subset_edges hu hf) huf
  have hge := honly g (p.edges_dropUntil_subset_edges hu hg) hug
  exact hp.isTrail.disjoint_edges_takeUntil_dropUntil hu hf (hfe.trans hge.symm ▸ hg)

private theorem reach_within_walk_avoiding {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y u v a b : V} (p : G.Walk x y) (he : s(a, b) ∉ p.edges)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (G.deleteEdges {s(a, b)}).Reachable u v := by
  have hs (w : V) (hw : w ∈ p.support) : (G.deleteEdges {s(a, b)}).Reachable x w :=
    reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p.takeUntil w hw, fun h => he (p.edges_takeUntil_subset_edges hw h)⟩
  exact (hs u hu).symm.trans (hs v hv)

private theorem terminal_edge_of_exchange {V : Type} [DecidableEq V]
    {G : SimpleGraph V} (tree : G.IsTree) {x y x' y' v u w : V}
    (p : G.Walk x y) (q : G.Walk x' y') (hp : p.IsPath)
    (ha : s(v, u) ∈ p.edges) (hb : s(v, w) ∈ q.edges) (hna : s(v, u) ∉ q.edges)
    (hother : ∀ f ∈ p.edges, f ≠ s(v, u) → f ∈ q.edges) :
    ∃ (z : V) (r : G.Walk v z) (r' : G.Walk u z),
      r.IsPath ∧ r'.IsPath ∧ r'.edges = s(v, u) :: r.edges ∧
      ∀ f, f ∈ r'.edges ↔ f ∈ p.edges := by
  have hadj := p.adj_of_mem_edges ha
  have hbridge := (isAcyclic_iff_forall_isBridge.mp tree.isAcyclic) (p.edges_subset_edgeSet ha)
  have hu : u ∉ q.support := fun h =>
    (isBridge_iff.mp hbridge) (reach_within_walk_avoiding q hna (q.fst_mem_support_of_mem_edges hb) h)
  have hend := endpoint_of_single_incident_edge hp (p.snd_mem_support_of_mem_edges ha) s(v, u)
    (fun f hf huf => by
      by_contra hne
      exact hu (Walk.mem_support_of_mem_edges (hother f hf hne) huf))
  have extract {z : V} (r' : G.Walk u z) (hr : r'.IsPath)
      (hedges : ∀ f, f ∈ r'.edges ↔ f ∈ p.edges) :
      ∃ r : G.Walk v z, r.IsPath ∧ r'.edges = s(v, u) :: r.edges := by
    have hmem : s(u, v) ∈ r'.edges := (hedges s(u, v)).mpr (Sym2.eq_swap ▸ ha)
    have hv := hr.eq_snd_of_mem_edges hmem
    have hn : ¬ r'.Nil := by
      intro hn
      rw [Walk.edges_eq_nil.mpr hn] at hmem
      exact List.not_mem_nil hmem
    let r : G.Walk v z := r'.tail.copy hv.symm rfl
    refine ⟨r, by simpa only [r, Walk.isPath_copy] using hr.tail, ?_⟩
    conv_lhs => rw [← r'.cons_tail_eq hn]
    simp [r, Walk.edges_cons, ← hv, Sym2.eq_swap]
  rcases hend with h | h
  · subst x
    obtain ⟨r, hr, heq⟩ := extract p hp (fun _ => Iff.rfl)
    exact ⟨y, r, p, hr, hp, heq, fun _ => Iff.rfl⟩
  · subst y
    have hedge (f : Sym2 V) : f ∈ p.reverse.edges ↔ f ∈ p.edges := by simp
    obtain ⟨r, hr, heq⟩ := extract p.reverse hp.reverse hedge
    exact ⟨x, r, p.reverse, hr, hp.reverse, heq, hedge⟩

private theorem same_path_end {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (tree : G.IsTree) {v x y : V} (p : G.Walk v x) (q : G.Walk v y)
    (hp : p.IsPath) (hq : q.IsPath) (hpn : ¬ p.Nil)
    (hsame : ∀ f, f ∈ p.edges ↔ f ∈ q.edges) : x = y := by
  obtain ⟨f, hf, hxf⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hpn).mp
    (Walk.end_mem_support _)
  have hx := Walk.mem_support_of_mem_edges ((hsame f).mp hf) hxf
  have heq : q.takeUntil x hx = p :=
    (tree.existsUnique_path v x).unique (hq.takeUntil hx) hp
  by_contra h
  obtain ⟨g, hg, _⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne h : ¬ (q.dropUntil x hx).Nil)).mp (Walk.start_mem_support _)
  have hm : g ∈ p.edges := (hsame g).mpr (q.edges_dropUntil_subset_edges hx hg)
  exact hq.isTrail.disjoint_edges_takeUntil_dropUntil hx (heq.symm ▸ hm) hg

private theorem exchange_one {E : Type} [DecidableEq E] (t : EdgeTree E)
    {a b : E} {v u w : Fin t.vertexCount} {S : Finset E}
    (diff : a ≠ b) (au : Touches t a v u) (bw : Touches t b v w)
    (ha : a ∉ S) (path_a : IsPathSet t (insert a S)) (path_b : IsPathSet t (insert b S)) :
    ∃ z, Between t v z S ∧ Between t u z (insert a S) := by
  classical
  obtain ⟨x, y, p, hp, hps⟩ := path_a
  obtain ⟨x', y', q, _, hqs⟩ := path_b
  have hap : s(v, u) ∈ p.edges := au ▸ (hps a).mp (Finset.mem_insert_self _ _)
  have hbq : s(v, w) ∈ q.edges := bw ▸ (hqs b).mp (Finset.mem_insert_self _ _)
  have haq : s(v, u) ∉ q.edges := by
    intro h
    have := (hqs a).mpr (au.symm ▸ h)
    simp [diff, ha] at this
  have hc (f : Sym2 (Fin t.vertexCount)) (hf : f ∈ p.edges) (hne : f ≠ s(v, u)) :
      f ∈ q.edges := by
    let l := t.edge.symm ⟨f, p.edges_subset_edgeSet hf⟩
    have hl : (t.edge l).val = f := congrArg Subtype.val (t.edge.apply_symm_apply _)
    apply hl ▸ (hqs l).mp _
    have hla : l ≠ a := by rintro rfl; exact hne (hl.symm.trans au)
    exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp ((hps l).mpr (hl.symm ▸ hf))).resolve_left hla)
  obtain ⟨z, r, r', hr, hr',hedges, heq⟩ := terminal_edge_of_exchange t.tree p q hp hap hbq haq hc
  refine ⟨z, ⟨r, hr, ?_⟩, ⟨r', hr', fun e => (hps e).trans (heq _).symm⟩⟩
  intro e
  by_cases he : e = a
  · subst e
    have hn : s(v, u) ∉ r.edges := by
      have hnodup := hr'.isTrail.edges_nodup
      rw [hedges, List.nodup_cons] at hnodup
      exact hnodup.1
    change (a ∈ S ↔ (t.edge a).val ∈ r.edges)
    rw [au]
    simp [ha, hn]
  · have hn : (t.edge e).val ≠ s(v, u) := by
      intro hh
      exact he (t.edge.injective (Subtype.val_injective (hh.trans au.symm)))
    have ht := (hps e).trans (heq _).symm
    simpa [he, hedges, hn] using ht

theorem exchange_forces_shared_endpoint {E : Type} [DecidableEq E]
    (t : EdgeTree E) (a b : E) (v u w : Fin t.vertexCount) (S : Finset E)
    (diff : a ≠ b) (au : Touches t a v u) (bw : Touches t b v w)
    (nonempty : S.Nonempty) (ha : a ∉ S) (hb : b ∉ S)
    (path_a : IsPathSet t (insert a S)) (path_b : IsPathSet t (insert b S)) :
    ∃ z, Between t v z S ∧ Between t u z (insert a S) ∧ Between t w z (insert b S) := by
  obtain ⟨z, hz, hu⟩ := exchange_one t diff au bw ha path_a path_b
  obtain ⟨z', ⟨q, hq, hqs⟩, hw⟩ := exchange_one t diff.symm bw au hb path_b path_a
  obtain ⟨p, hp, hps⟩ := hz
  obtain ⟨l, hl⟩ := nonempty
  have hpn : ¬ p.Nil := by
    intro hn
    have hm := (hps l).mp hl
    rw [Walk.edges_eq_nil.mpr hn] at hm
    exact List.not_mem_nil hm
  have heq : z = z' := same_path_end t.tree p q hp hq hpn (fun f => by
    by_cases h : f ∈ p.edges ∨ f ∈ q.edges
    · have hmember : f ∈ t.graph.edgeSet := h.elim (fun hf => p.edges_subset_edgeSet hf) (fun hf => q.edges_subset_edgeSet hf)
      let e := t.edge.symm ⟨f, hmember⟩
      have he : (t.edge e).val = f := congrArg Subtype.val (t.edge.apply_symm_apply _)
      exact he ▸ (hps e).symm.trans (hqs e)
    · tauto)
  exact ⟨z, ⟨p, hp, hps⟩, hu, heq.symm ▸ hw⟩

private theorem remove_start_edge {E : Type} [DecidableEq E] (t : EdgeTree E)
    {u v z : Fin t.vertexCount} {e : E} {S : Finset E}
    (he : e ∉ S) (hTouch : Touches t e u v) (h : Between t u z (insert e S)) :
    Between t v z S := by
  obtain ⟨p, hp, hps⟩ := h
  have hm : s(u, v) ∈ p.edges := hTouch ▸ (hps e).mp (Finset.mem_insert_self _ _)
  obtain ⟨hs, hn⟩ := hp.mk_start_mem_edges_iff.mp hm
  let q : t.graph.Walk v z := p.tail.copy hs.symm rfl
  have heq : p.edges = s(u, v) :: q.edges := by
    conv_lhs => rw [← p.cons_tail_eq hn]
    simp [q, Walk.edges_cons, hs]
  refine ⟨q, by simpa only [q, Walk.isPath_copy] using hp.tail, ?_⟩
  intro l
  by_cases hel : l = e
  · subst l
    have hnodup := hp.isTrail.edges_nodup
    rw [heq, List.nodup_cons] at hnodup
    change e ∈ S ↔ (t.edge e).val ∈ q.edges
    rw [hTouch]
    simp [he, hnodup.1]
  · have hne : (t.edge l).val ≠ s(u, v) := fun h =>
      hel (t.edge.injective (Subtype.val_injective (h.trans hTouch.symm)))
    simpa [hel, heq, hne] using hps l

theorem returns_named_uncontracted_path {n m : ℕ} (t : EdgeTree (Row n m))
    (o : Observation n m) (i j : Fin t.vertexCount)
    (ai : Incident t (marker o.left false) i) (bi : Incident t (marker o.left true) i)
    (aj : Incident t (marker o.right false) j) (bj : Incident t (marker o.right true) j)
    (aa : IsPathSet t (augmented o false false))
    (ba : IsPathSet t (augmented o true false))
    (ab : IsPathSet t (augmented o false true)) :
    Between t i j (o.events.map originalRow) := by
  classical
  obtain ⟨u, hu⟩ := ai
  obtain ⟨u', hu'⟩ := bi
  obtain ⟨w, hw⟩ := aj
  obtain ⟨w', hw'⟩ := bj
  let a : Row n m := marker o.left false
  let b : Row n m := marker o.right false
  let S : Finset (Row n m) := o.events.map originalRow
  have hab : a ≠ b := by simp [a, b, marker, o.distinct]
  have has : a ∉ S := by simp [a, S, marker, originalRow]
  have hbs : b ∉ S := by simp [b, S, marker, originalRow]
  have hprem : IsPathSet t (insert a (insert b S)) := aa
  have hright : IsPathSet t (insert b (insert a S)) := by
    simpa only [Finset.insert_comm] using hprem
  have hright' : IsPathSet t (insert (marker o.right true) (insert a S)) := by
    simpa only [augmented, Finset.insert_comm] using ab
  obtain ⟨z, hz, ⟨p, hp, hps⟩⟩ := exchange_one t
    (a := a) (b := marker o.left true) (v := i) (u := u) (w := u')
    (S := insert b S) (by simp [a, marker]) hu hu' (by simp [hab, has]) hprem ba
  obtain ⟨z', _, ⟨q, hq, hqs⟩⟩ := exchange_one t
    (a := b) (b := marker o.right true) (v := j) (u := w) (w := w')
    (S := insert a S) (by simp [b, marker]) hw hw' (by simp [hab.symm, hbs]) hright hright'
  have hbq : s(w, j) ∈ q.edges := by
    rw [Sym2.eq_swap]
    exact hw ▸ (hqs b).mp (Finset.mem_insert_self _ _)
  have hbp : s(w, j) ∈ p.edges := by
    rw [Sym2.eq_swap]
    exact hw ▸ (hps b).mp (by simp)
  have hsingle : ∀ f ∈ p.edges, w ∈ f → f = s(w, j) := by
    intro f hf hmem
    obtain ⟨⟨c, d⟩, rfl⟩ := Sym2.mk_surjective f
    have hqf : s(c,d) ∈ q.edges := by
      let l := t.edge.symm ⟨s(c,d), p.edges_subset_edgeSet hf⟩
      have hl : (t.edge l).val = s(c,d) := congrArg Subtype.val (t.edge.apply_symm_apply _)
      apply hl ▸ (hqs l).mp _
      rw [Finset.insert_comm]
      exact (hps l).mpr (hl.symm ▸ hf)
    have hs := hq.eq_snd_of_mem_edges hbq
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · change s(w, d) = s(w, j)
      rw [(hq.eq_snd_of_mem_edges hqf).trans hs.symm]
    · change s(c, w) = s(w, j)
      rw [Sym2.eq_swap] at hqf
      rw [Sym2.eq_swap, (hq.eq_snd_of_mem_edges hqf).trans hs.symm]
  have hwu : w ≠ u := by
    intro he
    have hap : s(i, u) ∈ p.edges := hu ▸ (hps a).mp (Finset.mem_insert_self _ _)
    have huw : w ∈ s(i, u) := by simp [he]
    have heq := hsingle _ hap huw
    have hae : (t.edge a).val = (t.edge b).val := hu.trans (heq.trans (Sym2.eq_swap.trans hw.symm))
    exact hab (t.edge.injective (Subtype.val_injective hae))
  have heq : w = z := (endpoint_of_single_incident_edge hp
    (p.fst_mem_support_of_mem_edges hbp) _ hsingle).resolve_left hwu
  subst z
  obtain ⟨r, hr, hrs⟩ := hz
  have hrev : Between t w i (insert b S) := by
    exact ⟨r.reverse, hr.reverse, fun e => by simpa using hrs e⟩
  have hTouch : Touches t b w j := hw.trans Sym2.eq_swap
  obtain ⟨final, hfinal, hset⟩ := remove_start_edge t hbs hTouch hrev
  exact ⟨final.reverse, hfinal.reverse, fun e => by
    simpa only [Walk.edges_reverse, List.mem_reverse] using hset e⟩

private theorem reachable_one_shore {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    {a b : V} (bridge : G.IsBridge s(a, b)) (x : V) :
    (G.deleteEdges {s(a, b)}).Reachable x a ∨
      (G.deleteEdges {s(a, b)}).Reachable x b := by
  classical
  obtain ⟨p, hp, _⟩ := tree.existsUnique_path x a
  by_cases he : s(a, b) ∈ p.edges
  · right
    have hb := p.snd_mem_support_of_mem_edges he
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p.takeUntil b hb, ?_⟩
    intro hr
    have hs : s(a, b) ∈ (p.dropUntil b hb).edges := by
      simpa using (isBridge_iff_forall_walk_mem_edges.mp bridge) (p.dropUntil b hb).reverse
    exact hp.isTrail.disjoint_edges_takeUntil_dropUntil hb hr hs
  · exact Or.inl (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, he⟩)

theorem path_is_root_symmetric_difference {m : ℕ} (t : EdgeTree (Fin m))
    (root u v : Fin t.vertexCount) (S : Finset (Fin m)) (ok : Between t u v S) :
    ∀ e, e ∈ S ↔ characterAt t root u e ≠ characterAt t root v e := by
  classical
  intro e
  obtain ⟨p, hp, hset⟩ := ok
  obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective (t.edge e).val
  change s(a, b) = (t.edge e).val at hab
  symm at hab
  have he := (t.edge e).property
  rw [hab] at he
  have hbridge : t.graph.IsBridge s(a, b) :=
    isAcyclic_iff_forall_isBridge.mp t.tree.isAcyclic he
  have no_ab : ¬ (t.graph.deleteEdges {s(a, b)}).Reachable a b := isBridge_iff.mp hbridge
  have hchar (x : Fin t.vertexCount) : characterAt t root x e = true ↔
      ¬ (t.graph.deleteEdges {s(a, b)}).Reachable root x := by
    unfold characterAt
    rw [decide_eq_true_eq]
    simp only [hab]
    obtain ⟨q, hq, _⟩ := t.tree.existsUnique_path root x
    exact ⟨fun ⟨w, hw, hm⟩ => (path_crosses_iff t.tree hw).mp hm,
      fun hn => ⟨q, hq, (path_crosses_iff t.tree hq).mpr hn⟩⟩
  rw [hset, hab, path_crosses_iff t.tree hp]
  have hshore (x y : Fin t.vertexCount) :
      (t.graph.deleteEdges {s(a, b)}).Reachable x y ↔
        ((t.graph.deleteEdges {s(a, b)}).Reachable x a ↔
          (t.graph.deleteEdges {s(a, b)}).Reachable y a) := by
    refine ⟨fun h => ⟨fun hx => h.symm.trans hx, h.trans⟩, ?_⟩
    intro h
    rcases reachable_one_shore t.tree hbridge x with hx | hx
    · exact hx.trans (h.mp hx).symm
    · rcases reachable_one_shore t.tree hbridge y with hy | hy
      · exact (no_ab ((h.mpr hy).symm.trans hx)).elim
      · exact hx.trans hy.symm
  rw [hshore u v]
  have hu := hchar u
  have hv := hchar v
  rw [hshore root u] at hu
  rw [hshore root v] at hv
  by_cases hr : (t.graph.deleteEdges {s(a, b)}).Reachable root a <;>
    cases hcu : characterAt t root u e <;> cases hcv : characterAt t root v e <;>
    simp only [hr, hcu, hcv, Bool.false_eq_true, true_iff, false_iff] at hu hv ⊢ <;> tauto

end GusfieldNamedPathsChallenge
