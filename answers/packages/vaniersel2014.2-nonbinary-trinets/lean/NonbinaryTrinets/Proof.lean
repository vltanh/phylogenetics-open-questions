module

public import NonbinaryTrinets.Defs

@[expose] public section

namespace NonbinaryTrinets

variable {V : Type} {edge : V → V → Prop}

private theorem walk_snoc {u v w : V} {path : List V}
    (hp : Walk edge u v path) (he : edge v w) : Walk edge u w (path ++ [w]) := by
  induction hp with
  | singleton v => exact .extend he (.singleton w)
  | extend he' _ ih => exact .extend he' (ih he)

private theorem walk_from_member {u v a : V} {path : List V}
    (hp : Walk edge u v path) (ha : a ∈ path) : ∃ q, Walk edge a v q := by
  induction hp with
  | singleton v =>
    have e : a = v := by simpa using ha
    subst a
    exact ⟨[v], .singleton v⟩
  | extend he tail ih =>
    rcases List.mem_cons.mp ha with e | h
    · subst a
      exact ⟨_, .extend he tail⟩
    · exact ih h

private theorem mem_before_last {u v : V} {path : List V} (hp : Walk edge u v path)
    (different : u ≠ v) : ∃ w, edge w v ∧ w ∈ path := by
  induction hp with
  | singleton => exact (different rfl).elim
  | @extend u b v path he hp ih =>
    by_cases e : b = v
    · subst v
      exact ⟨u, he, by simp⟩
    · obtain ⟨w, hw, hm⟩ := ih e
      exact ⟨w, hw, List.mem_cons_of_mem _ hm⟩

private theorem edge_of_tower (n m u v : ℕ) :
    Edge (tower n m).toDigraph u v ↔
      (∃ i < m, (u,v) ∈ stage n i) ∨ (v < n ∧ u = port n m) := by
  simp [Edge, tower, Prod.ext_iff, and_comm, eq_comm]

private theorem stage_bounds {n i u v : ℕ} (he : (u,v) ∈ stage n i) :
    port n i ≤ u ∧ u < v ∧ v ≤ port n (i+1) := by
  simp only [stage, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
  rcases he with h|h|h|h|h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [port] <;> omega

private theorem leaf_has_no_successor {n m u v : ℕ} (hu : u < n) :
    ¬ Edge (tower n m).toDigraph u v := by
  intro h
  rcases (edge_of_tower n m u v).mp h with ⟨i, _, he⟩ | ⟨_, he⟩
  · have := (stage_bounds he).1
    simp only [port] at this
    omega
  · simp only [port] at he
    omega

private theorem leaf_predecessor {n m u v : ℕ} (hv : v < n)
    (he : Edge (tower n m).toDigraph u v) : u = port n m := by
  rcases (edge_of_tower n m u v).mp he with ⟨i, _, hi⟩ | ⟨_, hu⟩
  · have b := stage_bounds hi
    simp only [port] at b
    omega
  · exact hu

private theorem last_port_successor {n m v : ℕ}
    (he : Edge (tower n m).toDigraph (port n m) v) : v < n := by
  rcases (edge_of_tower n m _ _).mp he with ⟨i, hi, hs⟩ | ⟨hv, _⟩
  · have b := stage_bounds hs
    simp only [port] at b
    omega
  · exact hv

private theorem reach_from_leaf {n m u v : ℕ} (hu : u < n)
    (r : Reach (tower n m).toDigraph u v) : v = u := by
  obtain ⟨q,hq⟩ := r
  cases hq with
  | singleton => rfl
  | extend he _ => exact (leaf_has_no_successor hu he).elim

private theorem reach_from_port {n m v : ℕ}
    (r : Reach (tower n m).toDigraph (port n m) v) : v = port n m ∨ v < n := by
  obtain ⟨q,hq⟩ := r
  cases hq with
  | singleton => exact Or.inl rfl
  | extend he hp =>
    have h := last_port_successor he
    exact Or.inr (reach_from_leaf h ⟨_,hp⟩ ▸ h)

private theorem root_reaches_port (n m i : ℕ) (hi : i ≤ m) :
    Reach (tower n m).toDigraph n (port n i) := by
  induction i with
  | zero =>
    rw [show port n 0 = n by simp [port]]
    exact ⟨[n], .singleton n⟩
  | succ i ih =>
    obtain ⟨path, hp⟩ := ih (by omega)
    have he : Edge (tower n m).toDigraph (port n i) (port n i + 1) := by
      apply (edge_of_tower n m _ _).mpr
      exact Or.inl ⟨i, by omega, by simp [stage]⟩
    have he' : Edge (tower n m).toDigraph (port n i + 1) (port n (i+1)) := by
      apply (edge_of_tower n m _ _).mpr
      exact Or.inl ⟨i, by omega, by simp [stage, port]; omega⟩
    exact ⟨_, walk_snoc (walk_snoc hp he) he'⟩

private theorem port_to_leaf {n m y : ℕ} (hy : y < n) :
    Edge (tower n m).toDigraph (port n m) y := by
  exact (edge_of_tower n m _ _).mpr (Or.inr ⟨hy,rfl⟩)

theorem tower_port_lsa (n m : ℕ) (Y : Finset ℕ)
    (subset : Y ⊆ (tower n m).labels) (size : 2 ≤ Y.card) :
    LSA (tower n m) Y (port n m) := by
  have leafBound {y : ℕ} (hy : y ∈ Y) : y < n := by
    exact Finset.mem_range.mp (subset hy)
  have hn : n ≤ port n m := by simp [port]
  refine ⟨by simp [tower], ?_, ?_⟩
  · intro y hy q hq
    obtain ⟨w, hw, hq'⟩ := mem_before_last hq (show n ≠ y by have := leafBound hy; omega)
    simpa [leaf_predecessor (leafBound hy) hw] using hq'
  · intro v _ dom
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨path,hpath⟩ := root_reaches_port n m m le_rfl
    have h := dom y hy (path ++ [y]) (walk_snoc hpath (port_to_leaf (leafBound hy)))
    rcases List.mem_append.mp h with h | h
    · exact walk_from_member hpath h
    · have e : v = y := by simpa using h
      subst v
      have pos : 0 < (Y.erase y).card := by
        rw [Finset.card_erase_of_mem hy]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp pos
      obtain ⟨different, hz⟩ := Finset.mem_erase.mp hz
      have h' := dom z hz (path ++ [z]) (walk_snoc hpath (port_to_leaf (leafBound hz)))
      have inPath : y ∈ path := by
        simpa [Ne.symm different] using h'
      have hy' := leafBound hy
      have r := reach_from_leaf hy' (walk_from_member hpath inPath)
      omega

theorem tower_not_root_recoverable (n m : ℕ) (size : 3 ≤ n) (positive : 1 ≤ m) :
    ¬ RootRecoverable (tower n m) := by
  intro hr
  have hd := tower_port_lsa n m (tower n m).labels (Finset.Subset.refl _) (by simpa [tower] using (show 2 ≤ n by omega))
  have r := hr.2.2 (port n m) hd.1 hd.2.1
  rcases reach_from_port r with h | h
  · change n = n + 3*m at h
    omega
  · change n < n at h
    omega

theorem tower_distinct (n m k : ℕ) (_size : 3 ≤ n) (distinct : m ≠ k) :
    ¬ Iso (tower n m) (tower n k) := by
  intro he
  obtain ⟨f, _⟩ := he.2.2.2.2.2.2
  have card := Fintype.card_congr f
  change Fintype.card (Finset.range (port n m + 1)) =
    Fintype.card (Finset.range (port n k + 1)) at card
  have sizes := (Fintype.card_coe (Finset.range (port n m + 1))).symm.trans
    (card.trans (Fintype.card_coe (Finset.range (port n k + 1))))
  simp only [Finset.card_range, port] at sizes
  omega

private def starRestriction (p : ℕ) (Y : Finset ℕ) : Network ℕ ℕ :=
  ⟨⟨insert p Y, starArcs p Y, p⟩, Y, id⟩

private theorem starArc_iff {p u v : ℕ} {Y : Finset ℕ} :
    (u,v) ∈ starArcs p Y ↔ u = p ∧ v ∈ Y := by
  simp [starArcs, Prod.ext_iff, and_comm, eq_comm]

private theorem starHull (n m : ℕ) (Y : Finset ℕ) (sub : Y ⊆ (tower n m).labels)
    (pos : Y.Nonempty) :
    hull (tower n m) Y (port n m) = (starRestriction (port n m) Y).toDigraph := by
  classical
  have leafBound {y : ℕ} (hy : y ∈ Y) : y < n := Finset.mem_range.mp (sub hy)
  have hn : n ≤ port n m := by simp [port]
  let keep := (tower n m).vertices.filter fun v =>
    Reach (tower n m).toDigraph (port n m) v ∧
    ∃ x ∈ Y, Reach (tower n m).toDigraph v ((tower n m).leaf x)
  have vertices : keep = insert (port n m) Y := by
    ext v
    constructor
    · intro hv
      have h := (Finset.mem_filter.mp hv).2
      rcases reach_from_port h.1 with eq | small
      · exact eq ▸ Finset.mem_insert_self (port n m) Y
      · obtain ⟨x,hx,rx⟩ := h.2
        have e := reach_from_leaf small rx
        change x = v at e
        exact Finset.mem_insert_of_mem (e ▸ hx)
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · obtain ⟨x,hx⟩ := pos
        exact Finset.mem_filter.mpr ⟨by simp [tower],
          ⟨[port n m], .singleton _⟩, x, hx,
          ⟨[port n m,x], .extend (port_to_leaf (leafBound hx)) (.singleton x)⟩⟩
      · have hv' := leafBound hv
        refine Finset.mem_filter.mpr ⟨?_, ?_, v, hv, ⟨[v], .singleton v⟩⟩
        · exact Finset.mem_range.mpr (by omega)
        · exact ⟨[port n m,v], .extend (port_to_leaf hv') (.singleton v)⟩
  have arcs : (tower n m).arcs.filter (fun e => e.1 ∈ keep ∧ e.2 ∈ keep) =
      starArcs (port n m) Y := by
    ext e
    obtain ⟨u,v⟩ := e
    simp only [Finset.mem_filter, vertices, starArc_iff]
    constructor
    · rintro ⟨he, hu, hv⟩
      change Edge (tower n m).toDigraph u v at he
      rcases Finset.mem_insert.mp hu with rfl | hu
      · have hv' := last_port_successor he
        exact ⟨rfl, (Finset.mem_insert.mp hv).resolve_left (by omega)⟩
      · exact (leaf_has_no_successor (leafBound hu) he).elim
    · rintro ⟨rfl, hv⟩
      exact ⟨port_to_leaf (leafBound hv), Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem hv⟩
  change Digraph.mk keep ((tower n m).arcs.filter (fun e => e.1 ∈ keep ∧ e.2 ∈ keep))
    (port n m) = Digraph.mk (insert (port n m) Y) (starArcs (port n m) Y) (port n m)
  rw [arcs, vertices]

private theorem starNormal (p : ℕ) (Y : Finset ℕ)
    (absent : p ∉ Y) (size : 2 ≤ Y.card) : Normal (starRestriction p Y).toDigraph := by
  have rootOut : outdegree (starRestriction p Y).toDigraph p = Y.card := by
    change ((starArcs p Y).filter fun e => e.1 = p).card = Y.card
    have all : (starArcs p Y).filter (fun e => e.1 = p) = starArcs p Y :=
      Finset.filter_eq_self.mpr fun e he => (starArc_iff.mp he).1
    rw [all, starArcs, Finset.card_image_of_injective]
    exact fun _ _ he => congrArg Prod.snd he
  refine ⟨by change outdegree (starRestriction p Y).toDigraph p ≠ 1; omega, ?_⟩
  intro v _ inOne outOne
  have first : ∀ e ∈ (starRestriction p Y).arcs, e.1 = p :=
    fun _ he => (starArc_iff.mp he).1
  have second : ∀ e ∈ (starRestriction p Y).arcs, e.2 ∈ Y :=
    fun _ he => (starArc_iff.mp he).2
  by_cases h : v = p
  · have empty : ((starRestriction p Y).arcs.filter fun e => e.2 = v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
      exact absent ((eq.trans h) ▸ second e he)
    simp [indegree, empty] at inOne
  · have empty : ((starRestriction p Y).arcs.filter fun e => e.1 = v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
      exact h (eq.symm.trans (first e he))
    simp [outdegree, empty] at outOne

private theorem starIsRestriction (n m : ℕ) (Y : Finset ℕ)
    (sub : Y ⊆ (tower n m).labels) (size : 2 ≤ Y.card) :
    Restriction (tower n m) Y (starRestriction (port n m) Y) := by
  have absent : port n m ∉ Y := by
    intro h
    have := Finset.mem_range.mp (sub h)
    simp only [port] at this
    omega
  have pos : Y.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨sub, size, rfl, fun _ _ => rfl, starNormal _ _ absent size,
    port n m, tower_port_lsa n m Y sub size, ?_⟩
  rw [starHull n m Y sub pos]

private theorem starIso (p q : ℕ) (Y : Finset ℕ) (hp : p ∉ Y) (hq : q ∉ Y) :
    Iso (starRestriction p Y) (starRestriction q Y) := by
  let forward (u : {v // v ∈ insert p Y}) : {v // v ∈ insert q Y} :=
    if h : u.val = p then ⟨q, Finset.mem_insert_self _ _⟩ else
      ⟨u.val, Finset.mem_insert_of_mem ((Finset.mem_insert.mp u.property).resolve_left h)⟩
  let reverse (u : {v // v ∈ insert q Y}) : {v // v ∈ insert p Y} :=
    if h : u.val = q then ⟨p, Finset.mem_insert_self _ _⟩ else
      ⟨u.val, Finset.mem_insert_of_mem ((Finset.mem_insert.mp u.property).resolve_left h)⟩
  have keep {u : {v // v ∈ insert p Y}} (h : u.val ≠ p) : u.val ∈ Y :=
    (Finset.mem_insert.mp u.property).resolve_left h
  have keep' {u : {v // v ∈ insert q Y}} (h : u.val ≠ q) : u.val ∈ Y :=
    (Finset.mem_insert.mp u.property).resolve_left h
  let e : {v // v ∈ insert p Y} ≃ {v // v ∈ insert q Y} := {
    toFun := forward
    invFun := reverse
    left_inv := fun u => by
      apply Subtype.ext
      by_cases h : u.val = p
      · simp [forward, reverse, h]
      · have hv : u.val ≠ q := fun e => hq (e ▸ keep h)
        simp [forward, reverse, h, hv]
    right_inv := fun u => by
      apply Subtype.ext
      by_cases h : u.val = q
      · simp [forward, reverse, h]
      · have hv : u.val ≠ p := fun e => hp (e ▸ keep' h)
        simp [forward, reverse, h, hv] }
  have root (u : {v // v ∈ insert p Y}) : (e u).val = q ↔ u.val = p := by
    by_cases h : u.val = p
    · simp [e, forward, h]
    · have hv : u.val ≠ q := fun eq => hq (eq ▸ keep h)
      simp [e, forward, h, hv]
  have leaves (u : {v // v ∈ insert p Y}) : (e u).val ∈ Y ↔ u.val ∈ Y := by
    by_cases h : u.val = p <;> simp [e, forward, h, hp, hq]
  refine ⟨rfl, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
    fun x hx => ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hx⟩, ?_, ?_,
    e, ?_, fun u hu => (root u).mpr hu, ?_⟩
  · rintro ⟨u,v⟩ he
    obtain ⟨rfl,hv⟩ := starArc_iff.mp he
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv⟩
  · rintro ⟨u,v⟩ he
    obtain ⟨rfl,hv⟩ := starArc_iff.mp he
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv⟩
  · intro u v
    simp only [starRestriction, starArc_iff]
    exact and_congr (root u).symm (leaves v).symm
  · intro x hx u hu
    change u.val = x at hu
    have h : u.val ≠ p := fun eq => hp ((hu.symm.trans eq) ▸ hx)
    change (e u).val = x
    calc
      (e u).val = u.val := by simp [e, forward, h]
      _ = x := hu

theorem tower_same_trinets (n m : ℕ) : SameTrinets (tower n m) (tower n 0) := by
  refine ⟨rfl, ?_⟩
  intro Y sub size
  have onThird : 2 ≤ Y.card := by omega
  have absent (k : ℕ) : port n k ∉ Y := by
    intro h
    have := Finset.mem_range.mp (sub h)
    simp only [port] at this
    omega
  exact ⟨starRestriction (port n m) Y, starRestriction (port n 0) Y,
    starIsRestriction n m Y sub onThird, starIsRestriction n 0 Y sub onThird,
    starIso _ _ _ (absent m) (absent 0)⟩

private theorem mem_stageVertices {n i v : ℕ} :
    v ∈ stageVertices n i ↔ port n i ≤ v ∧ v ≤ port n i + 3 := by
  simp only [stageVertices, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem stage_intersect_left {n i j u v : ℕ} (h : (u,v) ∈ stage n j)
    (hu : u ∈ stageVertices n i) : i ≤ j := by
  have b := stage_bounds h
  have hu' := mem_stageVertices.mp hu
  simp only [port] at b hu'
  omega

private theorem stage_intersect_right {n i j u v : ℕ} (h : (u,v) ∈ stage n j)
    (hv : v ∈ stageVertices n i) : j ≤ i := by
  have b := stage_bounds h
  have hv' := mem_stageVertices.mp hv
  simp only [port] at b hv'
  omega

private theorem stageArcSet (n m i : ℕ) (hi : i < m) :
    ArcSetWithin (tower n m).toDigraph (stageVertices n i) = stage n i := by
  ext e
  obtain ⟨u,v⟩ := e
  simp only [ArcSetWithin, Finset.mem_filter]
  constructor
  · rintro ⟨he,hu,hv⟩
    change Edge (tower n m).toDigraph u v at he
    rcases (edge_of_tower n m u v).mp he with ⟨j,_,hj⟩ | ⟨hv',_⟩
    · have same : j = i := le_antisymm (stage_intersect_right hj hv) (stage_intersect_left hj hu)
      simpa [same] using hj
    · have b := mem_stageVertices.mp hv
      simp only [port] at b
      omega
  · intro he
    have b := stage_bounds he
    refine ⟨(edge_of_tower n m _ _).mpr (Or.inl ⟨i,hi,he⟩),
      mem_stageVertices.mpr ?_, mem_stageVertices.mpr ?_⟩
    all_goals
      simp only [port] at b ⊢
      omega

theorem tower_stage_rank (n m i : ℕ) (hi : i < m) :
    Rank (tower n m).toDigraph (stageVertices n i) = 2 := by
  have vertices : (stageVertices n i).card = 4 := by
    simp [stageVertices, Finset.card_insert_of_notMem]
  have arcs : (stage n i).card = 5 := by
    simp [stage, Finset.card_insert_of_notMem]
  simp only [Rank, stageArcSet n m i hi, vertices, arcs]

theorem tower_stage_outgoing (n m i : ℕ) (hi : i < m) :
    Outgoing (tower n m).toDigraph (stageVertices n i) =
      if i + 1 < m then
        {(port n (i+1), port n (i+1) + 1), (port n (i+1), port n (i+1) + 2)}
      else starArcs (port n m) (Finset.range n) := by
  ext e
  obtain ⟨u,v⟩ := e
  simp only [Outgoing, Finset.mem_filter]
  change Edge (tower n m).toDigraph u v ∧ _ ↔ _
  rw [edge_of_tower]
  constructor
  · rintro ⟨⟨j,hj,e⟩|⟨hv,rfl⟩, hu, hn⟩
    · have lower := stage_intersect_left e hu
      have b := stage_bounds e
      have hb := mem_stageVertices.mp hu
      have endLt : port n i + 3 < v := by
        by_contra! notGt
        exact hn (mem_stageVertices.mpr ⟨by omega,notGt⟩)
      have ej : j = i+1 := by simp only [port] at b hb endLt; omega
      subst j
      have start : u = port n (i+1) := by simp only [port] at b hb ⊢; omega
      subst u
      simp [stage, Prod.ext_iff] at e
      rcases e with e|e <;> simp [hj, e]
    · have b := mem_stageVertices.mp hu
      have eq : i+1 = m := by simp only [port] at b; omega
      have notLt : ¬ i+1 < m := by omega
      simp [notLt, starArc_iff, hv]
  · by_cases next : i+1 < m
    · simp only [ite_eq_left next, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      all_goals
        refine ⟨Or.inl ⟨i+1,next,by simp [stage]⟩, mem_stageVertices.mpr ?_, ?_⟩
      all_goals
        simp only [mem_stageVertices, port]
        omega
    · simp only [ite_eq_right next, starArc_iff, Finset.mem_range]
      rintro ⟨rfl,hv⟩
      refine ⟨Or.inr ⟨hv,rfl⟩, mem_stageVertices.mpr ?_, ?_⟩
      all_goals
        simp only [mem_stageVertices, port] at *
        omega

end NonbinaryTrinets
