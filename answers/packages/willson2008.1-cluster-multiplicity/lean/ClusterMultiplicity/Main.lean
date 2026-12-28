import ClusterMultiplicity.Defs

namespace ClusterMultiplicity

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

omit [Fintype X] [DecidableEq X] in
private theorem mem_parents_iff (g : Network X V) (u v : V) :
    u ∈ g.parents v ↔ g.arc u v := by
  simp [Network.parents, Network.arc]

omit [Fintype X] [DecidableEq X] in
private theorem mem_children_iff (g : Network X V) (u v : V) :
    v ∈ g.children u ↔ g.arc u v := by
  simp [Network.children, Network.arc]

omit [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] in
private theorem reach_refl (g : Network X V) (v : V) : g.reach v v :=
  Relation.ReflTransGen.refl

omit [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] in
private theorem reach_arc (g : Network X V) {u v : V} (e : g.arc u v) : g.reach u v :=
  Relation.ReflTransGen.single e

omit [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] in
private theorem reach_trans (g : Network X V) {u v w : V}
    (uv : g.reach u v) (vw : g.reach v w) : g.reach u w :=
  uv.trans vw

omit [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] in
private theorem reach_strict (g : Network X V) {u v : V}
    (h : g.reach u v) (hne : u ≠ v) : Relation.TransGen g.arc u v :=
  (Relation.reflTransGen_iff_eq_or_transGen.mp h).resolve_left (Ne.symm hne)

omit [Fintype X] [DecidableEq X] in
private theorem arc_ne (g : Network X V) (good : g.valid) {u v : V}
    (h : g.arc u v) : u ≠ v := by
  intro eq
  subst v
  exact good.1 u (.single h)

omit [Fintype X] [DecidableEq X] in
private theorem reach_antisymm (g : Network X V) (good : g.valid) {u v : V}
    (uv : g.reach u v) (vu : g.reach v u) : u = v := by
  by_contra h
  exact good.1 u ((reach_strict g uv h).trans (reach_strict g vu (Ne.symm h)))

omit [Fintype X] [DecidableEq X] in
private theorem normal_reaches (g : Network X V) {u v : V}
    (h : Relation.ReflTransGen g.normalStep u v) : g.reach u v := by
  induction h with
  | refl => exact reach_refl g _
  | tail _ e ih => exact reach_trans g ih (reach_arc g e.1)

omit [Fintype X] [DecidableEq X] in
private theorem sole_parent (g : Network X V) {u v v' : V}
    (normal : g.normalStep u v) (edge : g.arc v' v) : v' = u := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp normal.2
  have hv : v' ∈ g.parents v := (mem_parents_iff g v' v).mpr edge
  have hu : u ∈ g.parents v := (mem_parents_iff g u v).mpr normal.1
  rw [hp, Finset.mem_singleton] at hv hu
  exact hv.trans hu.symm

omit [Fintype X] [DecidableEq X] in
private theorem before_normal_parent (g : Network X V) {p u v : V}
    (normal : g.normalStep p v) (reach : g.reach u v) :
    u = v ∨ g.reach u p := by
  rcases Relation.ReflTransGen.cases_tail reach with eq | ⟨w, h, e⟩
  · exact Or.inl eq.symm
  · exact Or.inr ((sole_parent g normal e) ▸ h)

omit [Fintype X] [DecidableEq X] in
private theorem comparable_on_normal_path (g : Network X V) {u v a : V}
    (normal : Relation.ReflTransGen g.normalStep v a) :
    g.reach u a → g.reach u v ∨ g.reach v u := by
  induction normal with
  | refl => exact Or.inl
  | tail path normal ih =>
    intro h
    rcases before_normal_parent g normal h with eq | prev
    · subst u
      exact Or.inr (reach_trans g (normal_reaches g path) (reach_arc g normal.1))
    · exact ih prev

omit [Fintype X] [DecidableEq X] in
private theorem witness_reach (g : Network X V) {v : V} {x : X} (h : g.witness v x) :
    g.reach v (g.sample x) :=
  normal_reaches g h

omit [Fintype X] [DecidableEq X] in
private theorem arc_no_middle (g : Network X V) (good : g.valid) {u v w : V}
    (e : g.arc u v) (uw : g.reach u w) (wv : g.reach w v) (neU : w ≠ u) (neV : w ≠ v) :
    False := by
  rcases good.2.2.1 u v e w uw wv with h | h
  · exact neU h
  · exact neV h

omit [Fintype X] [DecidableEq X] in
private theorem two_child_witnesses (g : Network X V) (good : g.valid)
    {v a b : V} (normal : g.normalStep v a) (edge : g.arc v b) (different : a ≠ b)
    {x y : X} (hx : g.witness a x) (hy : g.witness b y) {u : V}
    (ux : g.reach u (g.sample x)) (uy : g.reach u (g.sample y)) : g.reach u v := by
  by_contra huv
  have left : g.reach a u := by
    rcases comparable_on_normal_path g hx ux with ua | au
    · rcases before_normal_parent g normal ua with eq | uv
      · exact eq.symm ▸ reach_refl g a
      · exact False.elim (huv uv)
    · exact au
  rcases comparable_on_normal_path g hy uy with ub | bu
  · exact arc_no_middle g good edge (reach_arc g normal.1) (reach_trans g left ub)
      (Ne.symm (arc_ne g good normal.1)) different
  · have bx := reach_trans g bu ux
    have full : Relation.ReflTransGen g.normalStep v (g.sample x) :=
      (Relation.ReflTransGen.single normal).trans hx
    rcases comparable_on_normal_path g full bx with bv | vb
    · exact (arc_ne g good edge) (reach_antisymm g good (reach_arc g edge) bv)
    · have bax := comparable_on_normal_path g hx bx
      rcases bax with ba | ab
      · exact arc_no_middle g good normal.1 (reach_arc g edge) ba
          (Ne.symm (arc_ne g good edge)) different.symm
      · exact arc_no_middle g good edge (reach_arc g normal.1) ab
          (Ne.symm (arc_ne g good normal.1)) different

omit [Fintype X] [DecidableEq X] in
private theorem two_children (g : Network X V) (good : g.valid) (v : V)
    (unsampled : ¬ ∃ x : X, g.sample x = v) :
    ∃ a b, g.normalStep v a ∧ g.arc v b ∧ a ≠ b := by
  obtain ⟨x,hx⟩ := good.2.2.2.2 v
  rcases Relation.ReflTransGen.cases_head hx with eq | ⟨a, ha, _⟩
  · exact False.elim (unsampled ⟨x, eq.symm⟩)
  · have big : 1 < (g.children v).card := by
      by_contra! h
      exact unsampled (good.2.2.2.1 v h)
    have ha' : a ∈ g.children v := (mem_children_iff g v a).mpr ha.1
    have oneLess := Finset.card_erase_of_mem ha'
    have positive : 0 < ((g.children v).erase a).card := by omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp positive
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    exact ⟨a,b,ha,(mem_children_iff g v b).mp hb,hne.symm⟩

omit [Fintype V] [DecidableEq X] [DecidableEq V] in
theorem cluster_membership (g : Network X V) (v : V) (x : X) :
    x ∈ g.cluster v ↔ g.reach v (g.sample x) := by
  classical
  simp [Network.cluster]

omit [DecidableEq X] in
/-- Reversed cluster inclusion is exactly ancestry in a normal network. -/
theorem cluster_inclusion (g : Network X V) (good : g.valid) (u v : V) :
    g.cluster v ⊆ g.cluster u ↔ g.reach u v := by
  constructor
  · intro included
    by_cases sampled : ∃ x : X, g.sample x = v
    · obtain ⟨x, h⟩ := sampled
      have hx : x ∈ g.cluster v := (cluster_membership g v x).mpr (h.symm ▸ reach_refl g v)
      exact h ▸ (cluster_membership g u x).mp (included hx)
    · obtain ⟨a,b,ha,hb,different⟩ := two_children g good v sampled
      obtain ⟨x,hx⟩ := good.2.2.2.2 a
      obtain ⟨y,hy⟩ := good.2.2.2.2 b
      have vx := reach_trans g (reach_arc g ha.1) (witness_reach g hx)
      have vy := reach_trans g (reach_arc g hb) (witness_reach g hy)
      exact two_child_witnesses g good ha hb different hx hy
        ((cluster_membership g u x).mp (included ((cluster_membership g v x).mpr vx)))
        ((cluster_membership g u y).mp (included ((cluster_membership g v y).mpr vy)))
  · intro h x hx
    exact (cluster_membership g u x).mpr (reach_trans g h ((cluster_membership g v x).mp hx))

omit [Fintype X] [DecidableEq X] in
private theorem well_founded_paths (g : Network X V) (good : g.valid) :
    WellFounded (Relation.TransGen g.arc) := by
  let : Std.Irrefl (Relation.TransGen g.arc) := ⟨good.1⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

omit [Fintype X] [DecidableEq X] in
private theorem nonroot_has_parent (g : Network X V) (good : g.valid) (v : V)
    (h : v ≠ g.root) : (g.parents v).Nonempty := by
  rcases Relation.ReflTransGen.cases_tail (good.2.1 v) with eq | ⟨u, _, arc⟩
  · exact False.elim (h eq)
  · exact ⟨u, (mem_parents_iff g u v).mpr arc⟩

omit [Fintype X] [DecidableEq X] in
private theorem present_from_origin (g : Network X V) (good : g.valid) (s : Site V)
    (legal : s.valid g) (v : V) (present : s.state v = true) :
    ∃ o, s.origin = some o ∧ g.reach o v := by
  induction v using (well_founded_paths g good).induction with
  | h v ih =>
    by_cases origin : s.origin = some v
    · exact ⟨v, origin, reach_refl g v⟩
    · have notRoot : v ≠ g.root := by
        rintro rfl
        rw [legal.1] at present
        exact Bool.false_ne_true present
      have hpos := Finset.card_pos.mpr (nonroot_has_parent g good v notRoot)
      have parentPresent : ∃ u ∈ g.parents v, s.state u = true := by
        by_cases one : (g.parents v).card = 1
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          have isArc := (mem_parents_iff g u v).mp hu
          exact ⟨u, hu, (legal.2.2.2.2.1 u v ⟨isArc, one⟩ origin).symm.trans present⟩
        · exact ((legal.2.2.2.2.2 v (by omega)).1 present).resolve_left origin
      obtain ⟨u, hu, state⟩ := parentPresent
      have e := (mem_parents_iff g u v).mp hu
      obtain ⟨o, ho, reach⟩ := ih u (.single e) state
      exact ⟨o, ho, reach_trans g reach (reach_arc g e)⟩

omit [Fintype X] [DecidableEq X] in
private theorem normal_propagation (g : Network X V) (good : g.valid)
    (s : Site V) (legal : s.valid g) {o v w : V}
    (origin : s.origin = some o) (ov : g.reach o v)
    (normal : Relation.ReflTransGen g.normalStep v w) : s.state w = s.state v := by
  induction normal with
  | refl => rfl
  | tail path edge ih =>
    rename_i u z
    have notOrigin : s.origin ≠ some z := by
      intro ho
      have eq : o = z := Option.some.inj (origin.symm.trans ho)
      have ou := reach_trans g ov (normal_reaches g path)
      have zu : g.reach z u := eq ▸ ou
      exact (arc_ne g good edge.1) (reach_antisymm g good (reach_arc g edge.1) zu)
    exact (legal.2.2.2.2.1 u z edge notOrigin).trans ih

omit [Fintype X] [DecidableEq X] in
private theorem origin_to_child (g : Network X V) (good : g.valid)
    (s : Site V) (legal : s.valid g) {o v : V}
    (ho : s.origin = some o) (e : g.arc o v) : s.state v = true := by
  have hm := (mem_parents_iff g o v).mpr e
  have hp := Finset.card_pos.mpr (show (g.parents v).Nonempty from ⟨o,hm⟩)
  by_cases one : (g.parents v).card = 1
  · have hn : s.origin ≠ some v := fun hv => arc_ne g good e (Option.some.inj (ho.symm.trans hv))
    exact (legal.2.2.2.2.1 o v ⟨e,one⟩ hn).trans (legal.2.2.2.1 o ho)
  · exact (legal.2.2.2.2.2 v (by omega)).2 o hm ho

omit [Fintype V] [DecidableEq X] [DecidableEq V] in
theorem support_membership (g : Network X V) (s : Site V) (x : X) :
    x ∈ s.support g ↔ s.state (g.sample x) = true := by
  simp [Site.support]

omit [DecidableEq X] in
/-- Under the Simple Homoplasy Model, the observed support determines the origin. -/
theorem site_origin (g : Network X V) (good : g.valid) (s : Site V) (legal : s.valid g) :
    (s.support g = ∅ ↔ s.origin = none) ∧
    (∀ o, s.origin = some o → g.greatestAncestor (s.support g) o) := by
  constructor
  · constructor
    · intro empty
      cases h : s.origin with
      | none => rfl
      | some o =>
        obtain ⟨x,hx⟩ := good.2.2.2.2 o
        have state := (normal_propagation g good s legal h (reach_refl g o) hx).trans
          (legal.2.2.2.1 o h)
        have member := (support_membership g s x).mpr state
        simp [empty] at member
    · intro none
      ext x
      simp [support_membership, legal.2.2.1 none]
  · intro o origin
    constructor
    · intro x hx
      obtain ⟨u, hu, reach⟩ := present_from_origin g good s legal _ ((support_membership g s x).mp hx)
      exact Option.some.inj (hu.symm.trans origin) ▸ reach
    · intro u common
      by_cases sampled : ∃ x : X, g.sample x = o
      · obtain ⟨x, h⟩ := sampled
        have xPresent : s.state (g.sample x) = true := h.symm ▸ legal.2.2.2.1 o origin
        exact h ▸ common x ((support_membership g s x).mpr xPresent)
      · obtain ⟨a,b,ha,hb,diff⟩ := two_children g good o sampled
        obtain ⟨x,hx⟩ := good.2.2.2.2 a
        obtain ⟨y,hy⟩ := good.2.2.2.2 b
        have xp := (normal_propagation g good s legal origin (reach_arc g ha.1) hx).trans
          (origin_to_child g good s legal origin ha.1)
        have yp := (normal_propagation g good s legal origin (reach_arc g hb) hy).trans
          (origin_to_child g good s legal origin hb)
        exact two_child_witnesses g good ha hb diff hx hy
          (common x ((support_membership g s x).mpr xp))
          (common y ((support_membership g s y).mpr yp))

omit [DecidableEq X] in
/-- Every chosen normal witness gives the same recovered ancestral state. -/
theorem ancestral_state (g : Network X V) (good : g.valid) (s : Site V) (legal : s.valid g)
    (v : V) (x : X) (witness : g.witness v x) :
    s.state v = true ↔ (∃ o, s.origin = some o ∧ g.reach o v) ∧ x ∈ s.support g := by
  constructor
  · intro present
    obtain ⟨o,ho,h⟩ := present_from_origin g good s legal v present
    exact ⟨⟨o,ho,h⟩, (support_membership g s x).mpr
      ((normal_propagation g good s legal ho h witness).trans present)⟩
  · rintro ⟨⟨o,ho,h⟩, hx⟩
    exact (normal_propagation g good s legal ho h witness).symm.trans
      ((support_membership g s x).mp hx)


omit [DecidableEq X] in
private theorem cluster_nonempty (g : Network X V) (good : g.valid) (v : V) :
    (g.cluster v).Nonempty := by
  obtain ⟨x,hx⟩ := good.2.2.2.2 v
  exact ⟨x,(cluster_membership g v x).mpr (witness_reach g hx)⟩

omit [DecidableEq X] in
/-- The root cluster contains every sample. -/
theorem root_cluster (g : Network X V) (good : g.valid) : g.cluster g.root = Finset.univ := by
  ext x
  exact ⟨fun _ => Finset.mem_univ x, fun _ => (cluster_membership g _ x).mpr (good.2.1 _)⟩

omit [Fintype V] in
private theorem marker_count_le (g : Network X V) (sites : List (Site V)) (v : V) :
    (sites.filter (fun s => decide (s.origin = some v ∧ s.support g = g.cluster v))).length ≤
      multiplicity (sites.map (Site.support g)) (g.cluster v) := by
  unfold multiplicity
  rw [List.filter_map, List.length_map]
  induction sites with
  | nil => simp
  | cons s sites ih =>
    simp at ih
    by_cases hs : s.support g = g.cluster v
    · by_cases ho : s.origin = some v <;> simp [Function.comp_apply, hs, ho] <;> omega
    · simp [Function.comp_apply, hs]
      exact ih

private theorem family_mem_iff (data : List (Finset X)) (b : ℕ) (s : Finset X) :
    s ∈ family data b ↔ s = Finset.univ ∨ s.Nonempty ∧ b < multiplicity data s := by
  classical
  have positive (h : b < multiplicity data s) : s ∈ data := by
    by_contra no
    have empty : data.filter (fun t => decide (t = s)) = [] :=
      List.filter_eq_nil_iff.mpr (fun t ht => by
        intro h
        exact no ((of_decide_eq_true h) ▸ ht))
    simp [multiplicity, empty] at h
  unfold family
  simp only [Finset.mem_insert, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro (h | ⟨_,hn,hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hn,hb⟩
  · rintro (h | ⟨hn,hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨positive hb,hn,hb⟩

/-- Thresholding the observed support frequencies recovers every cluster. -/
theorem recover_clusters (g : Network X V) (good : g.valid) (sites : List (Site V))
    (b : ℕ) (markers : markerCondition g sites b) :
    family (sites.map (Site.support g)) b = Finset.univ.image g.cluster := by
  classical
  ext s
  rw [family_mem_iff, Finset.mem_image]
  constructor
  · rintro (h | ⟨hn,hb⟩)
    · exact ⟨g.root, Finset.mem_univ _, (root_cluster g good).trans h.symm⟩
    · by_contra none
      have never (v : V) : g.cluster v ≠ s := fun eq => none ⟨v, Finset.mem_univ _, eq⟩
      exact (not_lt_of_ge (markers.2 s hn never)) hb
  · rintro ⟨v, _, rfl⟩
    by_cases hv : v = g.root
    · exact Or.inl (hv.symm ▸ root_cluster g good)
    · exact Or.inr ⟨cluster_nonempty g good v,
        (markers.1 v hv).trans_le (marker_count_le g sites v)⟩

omit [DecidableEq X] in
private theorem cluster_injective (g : Network X V) (good : g.valid) :
    Function.Injective g.cluster := by
  intro u v eq
  exact reach_antisymm g good ((cluster_inclusion g good u v).mp eq.ge)
    ((cluster_inclusion g good v u).mp eq.le)

private theorem strict_cluster (g : Network X V) (good : g.valid) (u v : V) :
    g.cluster v ⊂ g.cluster u ↔ g.reach u v ∧ u ≠ v := by
  rw [Finset.ssubset_iff_subset_ne, cluster_inclusion g good]
  exact and_congr_right (fun _ => ⟨fun h eq => h (congrArg g.cluster eq.symm),
    fun h eq => h (cluster_injective g good eq.symm)⟩)

omit [Fintype X] [DecidableEq X] in
private theorem edge_of_no_middle (g : Network X V) (good : g.valid)
    {u v : V} (reach : g.reach u v) (different : u ≠ v)
    (no : ∀ w, g.reach u w → g.reach w v → w = u ∨ w = v) : g.arc u v := by
  rcases Relation.ReflTransGen.cases_head reach with same | ⟨w, edge, toEnd⟩
  · exact False.elim (different same)
  · rcases no w (reach_arc g edge) toEnd with first | last
    · exact False.elim ((arc_ne g good edge) first.symm)
    · exact last ▸ edge

/-- The recovered cluster diagram gives arcs by covers and sampled vertices by least clusters. -/
theorem recover_arcs_labels (g : Network X V) (good : g.valid) (sites : List (Site V))
    (b : ℕ) (markers : markerCondition g sites b) :
    Function.Injective g.cluster ∧
    (∀ u v, g.arc u v ↔ cover (family (sites.map (Site.support g)) b) (g.cluster u) (g.cluster v)) ∧
    (∀ x : X, x ∈ g.cluster (g.sample x) ∧
      ∀ s ∈ family (sites.map (Site.support g)) b, x ∈ s → g.cluster (g.sample x) ⊆ s) := by
  classical
  have fam := recover_clusters g good sites b markers
  refine ⟨cluster_injective g good, ?_, ?_⟩
  · intro u v
    rw [fam]
    constructor
    · intro e
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (strict_cluster g good u v).mpr ⟨reach_arc g e, arc_ne g good e⟩, ?_⟩
      rintro ⟨s, hs, low, high⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨wv, nwv⟩ := (strict_cluster g good w v).mp low
      obtain ⟨uw, nuw⟩ := (strict_cluster g good u w).mp high
      exact arc_no_middle g good e uw wv nuw.symm nwv
    · rintro ⟨_, _, h, no⟩
      obtain ⟨reach, ne⟩ := (strict_cluster g good u v).mp h
      apply edge_of_no_middle g good reach ne
      intro w uw wv
      by_contra! bad
      exact no ⟨g.cluster w, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (strict_cluster g good w v).mpr ⟨wv, bad.2⟩,
        (strict_cluster g good u w).mpr ⟨uw, bad.1.symm⟩⟩
  · intro x
    refine ⟨(cluster_membership g _ x).mpr (reach_refl g _), ?_⟩
    intro s hs hit
    rw [fam] at hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact (cluster_inclusion g good v _).mpr ((cluster_membership g v x).mp hit)

omit [Fintype X] [DecidableEq X] in
private theorem greatest_unique (g : Network X V) (good : g.valid) {supports : Finset X}
    {v w : V} (hv : g.greatestAncestor supports v) (hw : g.greatestAncestor supports w) :
    v = w :=
  reach_antisymm g good (hw.2 v hv.1) (hv.2 w hw.1)

omit [DecidableEq X] in
private theorem observed_origin (g : Network X V) (good : g.valid) (s : Site V)
    (legal : s.valid g) : originFromObservation g (s.support g) = s.origin := by
  classical
  unfold originFromObservation
  split
  · rename_i h
    cases ho : s.origin with
    | none => exact False.elim (Finset.not_nonempty_empty
        ((site_origin g good s legal).1.mpr ho ▸ h.1))
    | some o => exact congrArg some (greatest_unique g good (Classical.choose_spec h.2)
        ((site_origin g good s legal).2 o ho))
  · rename_i h
    cases ho : s.origin with
    | none => rfl
    | some o =>
      exfalso
      apply h
      refine ⟨?_, ⟨o, (site_origin g good s legal).2 o ho⟩⟩
      apply Finset.ne_empty_iff_nonempty.mp
      intro empty
      have impossible := ho.symm.trans ((site_origin g good s legal).1.mp empty)
      simp at impossible

/-- A legal site's full origin and state assignment is recovered from its support. -/
theorem site_from_observation (g : Network X V) (good : g.valid) (s : Site V)
    (legal : s.valid g) : siteFromObservation g (s.support g) = s := by
  classical
  have extensional (a b : Site V) (ho : a.origin = b.origin) (hs : a.state = b.state) : a = b := by
    cases a
    cases b
    simp_all
  apply extensional
  · exact observed_origin g good s legal
  · funext v
    apply Bool.eq_iff_iff.mpr
    change (decide (∃ o, originFromObservation g (s.support g) = some o ∧
      g.reach o v ∧ ∃ x ∈ s.support g, g.witness v x) = true) ↔ _
    rw [decide_eq_true_eq, observed_origin g good s legal]
    constructor
    · rintro ⟨o,ho,h,x,hx,hw⟩
      exact (ancestral_state g good s legal v x hw).mpr ⟨⟨o,ho,h⟩, hx⟩
    · intro hv
      obtain ⟨x,hx⟩ := good.2.2.2.2 v
      obtain ⟨⟨o,ho,reach⟩,hit⟩ := (ancestral_state g good s legal v x hx).mp hv
      exact ⟨o,ho,reach,x,hit,hx⟩

omit [DecidableEq X] in
/-- A full observed cluster support can originate only at its corresponding vertex. -/
theorem complete_support_origin (g : Network X V) (good : g.valid) (s : Site V)
    (legal : s.valid g) (v : V) (full : s.support g = g.cluster v) :
    s.origin = some v := by
  have hv : g.greatestAncestor (s.support g) v := by
    rw [full]
    exact ⟨fun x hx => (cluster_membership g v x).mp hx,
      fun u common => (cluster_inclusion g good u v).mp (fun x hx =>
        (cluster_membership g u x).mpr (common x hx))⟩
  cases ho : s.origin with
  | none =>
    have h := (site_origin g good s legal).1.mpr ho
    rw [full] at h
    exact False.elim (Finset.not_nonempty_empty (h ▸ cluster_nonempty g good v))
  | some o =>
    exact congrArg some (greatest_unique g good ((site_origin g good s legal).2 o ho) hv)

private theorem marker_count_eq (g : Network X V) (good : g.valid) (sites : List (Site V))
    (legal : ∀ s ∈ sites, s.valid g) (v : V) :
    (sites.filter (fun s => decide (s.origin = some v ∧ s.support g = g.cluster v))).length =
      multiplicity (sites.map (Site.support g)) (g.cluster v) := by
  unfold multiplicity
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro s hs
  have equal : (s.origin = some v ∧ s.support g = g.cluster v) ↔ s.support g = g.cluster v :=
    ⟨And.right, fun full => ⟨complete_support_origin g good s (legal s hs) v full, full⟩⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq, Function.comp_apply] using equal

/-- The marker hypothesis is equivalent to the observable strict frequency test. -/
theorem markers_iff_frequency (g : Network X V) (good : g.valid) (sites : List (Site V))
    (legal : ∀ s ∈ sites, s.valid g) (b : ℕ) :
    markerCondition g sites b ↔
      (∀ v, v ≠ g.root → b < multiplicity (sites.map (Site.support g)) (g.cluster v)) ∧
      (∀ c : Finset X, c.Nonempty → (∀ v, g.cluster v ≠ c) →
        multiplicity (sites.map (Site.support g)) c ≤ b) := by
  simp only [markerCondition, marker_count_eq g good sites legal]


section Relabel

variable {W : Type} [Fintype W] [DecidableEq W]

private def relabel (g : Network X V) (e : V ≃ W) : Network X W :=
  ⟨g.arcs.map (Equiv.prodCongr e e).toEmbedding, ⟨fun x => e (g.sample x), e.injective.comp g.sample.injective⟩, g.rootLabel⟩

omit [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem relabel_arc (g : Network X V) (e : V ≃ W) (u v : V) :
    (relabel g e).arc (e u) (e v) ↔ g.arc u v := by
  unfold Network.arc relabel
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩, hit, eq⟩
    change (e a,e b) = (e u,e v) at eq
    obtain ⟨ha,hb⟩ := Prod.mk.inj eq
    simpa [e.injective ha, e.injective hb] using hit
  · intro edge
    exact ⟨(u,v),edge,rfl⟩

omit [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem relabel_trans (g : Network X V) (e : V ≃ W) (u v : V) :
    Relation.TransGen (relabel g e).arc (e u) (e v) ↔ Relation.TransGen g.arc u v := by
  constructor
  · intro h
    have inv (a b : W) (edge : (relabel g e).arc a b) : g.arc (e.symm a) (e.symm b) :=
      (relabel_arc g e _ _).mp (by simpa using edge)
    have step := Relation.TransGen.lift e.symm (fun a b edge => inv a b edge) (e u) (e v) h
    simpa [Function.onFun] using step
  · exact Relation.TransGen.lift e (fun a b edge => (relabel_arc g e a b).mpr edge) u v

omit [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem relabel_reach (g : Network X V) (e : V ≃ W) (u v : V) :
    (relabel g e).reach (e u) (e v) ↔ g.reach u v := by
  simp only [Network.reach, Relation.reflTransGen_iff_eq_or_transGen,
    relabel_trans, Equiv.apply_eq_iff_eq]

omit [Fintype X] [DecidableEq X] in
private theorem relabel_parents (g : Network X V) (e : V ≃ W) (v : V) :
    (relabel g e).parents (e v) = (g.parents v).map e.toEmbedding := by
  ext y
  obtain ⟨u,rfl⟩ := e.surjective y
  rw [mem_parents_iff, relabel_arc, ← mem_parents_iff, Finset.mem_map]
  constructor
  · exact fun h => ⟨u,h,rfl⟩
  · rintro ⟨a,h,eq⟩
    exact (e.injective eq) ▸ h

omit [Fintype X] [DecidableEq X] in
private theorem relabel_children (g : Network X V) (e : V ≃ W) (v : V) :
    (relabel g e).children (e v) = (g.children v).map e.toEmbedding := by
  ext y
  obtain ⟨u,rfl⟩ := e.surjective y
  rw [mem_children_iff, relabel_arc, ← mem_children_iff, Finset.mem_map]
  constructor
  · exact fun h => ⟨u,h,rfl⟩
  · rintro ⟨a,h,eq⟩
    exact (e.injective eq) ▸ h

omit [Fintype X] [DecidableEq X] in
private theorem relabel_normal (g : Network X V) (e : V ≃ W) (u v : V) :
    (relabel g e).normalStep (e u) (e v) ↔ g.normalStep u v := by
  simp [Network.normalStep, relabel_arc, relabel_parents]

private theorem relabel_valid (g : Network X V) (good : g.valid) (e : V ≃ W) :
    (relabel g e).valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v h
    obtain ⟨v,rfl⟩ := e.surjective v
    exact good.1 v ((relabel_trans g e v v).mp h)
  · intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    exact (relabel_reach g e g.root v).mpr (good.2.1 v)
  · intro u v edge w uw wv
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨w,rfl⟩ := e.surjective w
    have h := good.2.2.1 u v ((relabel_arc g e _ _).mp edge) w
      ((relabel_reach g e _ _).mp uw) ((relabel_reach g e _ _).mp wv)
    simpa using h
  · intro v small
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [relabel_children, Finset.card_map] at small
    obtain ⟨x,h⟩ := good.2.2.2.1 v small
    exact ⟨x, congrArg e h⟩
  · intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨x,h⟩ := good.2.2.2.2 v
    exact ⟨x, Relation.ReflTransGen.lift e
      (fun u w edge => (relabel_normal g e u w).mpr edge) v (g.sample x) h⟩

private theorem relabel_cluster (g : Network X V) (e : V ≃ W) (v : V) :
    (relabel g e).cluster (e v) = g.cluster v := by
  ext x
  rw [cluster_membership, cluster_membership]
  exact relabel_reach g e v (g.sample x)

private def relabelSite (s : Site V) (e : V ≃ W) : Site W :=
  ⟨s.origin.map e, s.state ∘ e.symm⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem relabel_origin (s : Site V) (e : V ≃ W) (v : V) :
    (relabelSite s e).origin = some (e v) ↔ s.origin = some v := by
  cases h : s.origin with
  | none => simp [relabelSite,h]
  | some u => simp [relabelSite,h]

private theorem relabel_site_valid (g : Network X V) (s : Site V) (legal : s.valid g)
    (e : V ≃ W) : (relabelSite s e).valid (relabel g e) := by
  rcases legal with ⟨rootState, rootOrigin, empty, origin, inherit, hybrid⟩
  have state (v : V) : (relabelSite s e).state (e v) = s.state v := by simp [relabelSite]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (relabelSite s e).state (e g.root) = false
    rw [state,rootState]
  · change (relabelSite s e).origin ≠ some (e g.root)
    exact fun eq => rootOrigin ((relabel_origin s e g.root).mp eq)
  · intro h v
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [state]
    apply empty
    cases ho : s.origin with
    | none => rfl
    | some o => simp [relabelSite,ho] at h
  · intro v h
    obtain ⟨v,rfl⟩ := e.surjective v
    exact (state v).trans (origin v ((relabel_origin s e v).mp h))
  · intro u v step no
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [state,state]
    exact inherit u v ((relabel_normal g e _ _).mp step)
      (fun eq => no ((relabel_origin s e v).mpr eq))
  · intro v size
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [relabel_parents,Finset.card_map] at size
    obtain ⟨positive, immediate⟩ := hybrid v size
    constructor
    · intro hit
      rw [state] at hit
      rcases positive hit with h | ⟨u,hu,h⟩
      · exact Or.inl ((relabel_origin s e v).mpr h)
      · refine Or.inr ⟨e u, ?_, (state u).trans h⟩
        rw [relabel_parents,Finset.mem_map]
        exact ⟨u,hu,rfl⟩
    · intro u hu ho
      obtain ⟨u,rfl⟩ := e.surjective u
      rw [mem_parents_iff,relabel_arc,← mem_parents_iff] at hu
      exact (state v).trans (immediate u hu ((relabel_origin s e u).mp ho))

omit [Fintype V] [DecidableEq X] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem relabel_support (g : Network X V) (s : Site V) (e : V ≃ W) :
    (relabelSite s e).support (relabel g e) = s.support g := by
  ext x
  rw [support_membership, support_membership]
  change s.state (e.symm (e (g.sample x))) = true ↔ s.state (g.sample x) = true
  rw [e.symm_apply_apply]


omit [Fintype V] [DecidableEq X] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem relabel_data (g : Network X V) (sites : List (Site V)) (e : V ≃ W) :
    (sites.map (fun s => relabelSite s e)).map (Site.support (relabel g e)) =
      sites.map (Site.support g) := by
  rw [List.map_map]
  exact List.map_congr_left (fun s _ => relabel_support g s e)

private theorem relabel_legal_sites (g : Network X V) (sites : List (Site V))
    (legal : ∀ s ∈ sites, s.valid g) (e : V ≃ W) :
    ∀ s ∈ sites.map (fun t => relabelSite t e), s.valid (relabel g e) := by
  intro s hit
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hit
  exact relabel_site_valid g t (legal t ht) e

private theorem relabel_markers (g : Network X V) (good : g.valid)
    (sites : List (Site V)) (legal : ∀ s ∈ sites, s.valid g) (b : ℕ)
    (marker : markerCondition g sites b) (e : V ≃ W) :
    markerCondition (relabel g e) (sites.map (fun s => relabelSite s e)) b := by
  rw [markers_iff_frequency (relabel g e) (relabel_valid g good e) _
    (relabel_legal_sites g sites legal e), relabel_data]
  obtain ⟨first,second⟩ := (markers_iff_frequency g good sites legal b).mp marker
  constructor
  · intro w hw
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [relabel_cluster]
    exact first v (fun eq => hw (congrArg e eq))
  · intro c hc no
    exact second c hc (fun v hit => no (e v) ((relabel_cluster g e v).trans hit))

end Relabel


omit [Fintype X] in
private theorem candidate_order (f : Finset (Finset X)) (g : Network X (Candidate f))
    (arcs : ∀ u v, g.arc u v ↔ cover f u.val v.val) (u v : Candidate f) :
    g.reach u v ↔ v.val ⊆ u.val := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact Finset.Subset.rfl
    | tail _ edge ih =>
      exact (Finset.ssubset_iff_subset_ne.mp ((arcs _ _).mp edge).2.2.1).1.trans ih
  · revert v
    induction u using (measure (fun w : Candidate f => w.val.card)).wf.induction with
    | h u ih =>
      intro v incl
      by_cases same : u = v
      · exact same ▸ reach_refl g u
      · have strict : v.val ⊂ u.val := Finset.ssubset_iff_subset_ne.mpr
          ⟨incl, fun eq => same (Subtype.ext eq.symm)⟩
        let interval := (Finset.univ : Finset (Candidate f)).filter
          (fun w => v.val ⊆ w.val ∧ w.val ⊂ u.val)
        have nonempty : interval.Nonempty := ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.Subset.rfl, strict⟩⟩
        obtain ⟨w, hw, maximal⟩ := Finset.exists_max_image interval (fun h => h.val.card) nonempty
        obtain ⟨vw, wu⟩ := (Finset.mem_filter.mp hw).2
        have c : cover f u.val w.val := by
          refine ⟨u.property,w.property,wu,?_⟩
          rintro ⟨middle, hm, wm, mu⟩
          have hit : (⟨middle,hm⟩ : Candidate f) ∈ interval := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, vw.trans (Finset.ssubset_iff_subset_ne.mp wm).1, mu⟩
          exact (not_lt_of_ge (maximal _ hit)) (Finset.card_lt_card wm)
        exact reach_trans g (reach_arc g ((arcs u w).mpr c)) (ih w (Finset.card_lt_card wu) v vw)

private theorem candidate_clusters (f : Finset (Finset X)) (g : Network X (Candidate f))
    (labels : ∀ x, x ∈ (g.sample x).val ∧ ∀ s ∈ f, x ∈ s → (g.sample x).val ⊆ s)
    (arcs : ∀ u v, g.arc u v ↔ cover f u.val v.val) (v : Candidate f) :
    g.cluster v = v.val := by
  ext x
  rw [cluster_membership, candidate_order f g arcs]
  exact ⟨fun subset => subset (labels x).1, fun hit => (labels x).2 v.val v.property hit⟩

/-- The candidate cluster diagram recognizes exactly the promised observations. -/
theorem recognition_iff (data : List (Finset X)) (b : ℕ) (r : X) :
    recognizer data b r ↔ admits data b r := by
  classical
  constructor
  · rintro ⟨g, rootName, rootValue, good, labels, arcs, checked⟩
    let sites := data.map (siteFromObservation g)
    have hs : ∀ s ∈ sites, s.valid g := by
      intro s hit
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      exact (checked c hc).1
    have hdata : sites.map (Site.support g) = data := by
      calc
        _ = data.map id := by
          change (data.map (siteFromObservation g)).map (Site.support g) = data.map id
          rw [List.map_map]
          exact List.map_congr_left (fun c hc => (checked c hc).2)
        _ = _ := List.map_id _
    have classes := candidate_clusters (family data b) g labels arcs
    have hm : markerCondition g sites b := by
      rw [markers_iff_frequency g good sites hs, hdata]
      constructor
      · intro v hv
        rw [classes]
        have member := (family_mem_iff data b v.val).mp v.property
        rcases member with hroot | ⟨_,hit⟩
        · exact False.elim (hv (Subtype.ext (hroot.trans rootValue.symm)))
        · exact hit
      · intro c hc nothing
        by_contra! exceeds
        have hit := (family_mem_iff data b c).mpr (Or.inr ⟨hc,exceeds⟩)
        exact nothing ⟨c,hit⟩ (classes ⟨c,hit⟩)
    let e := Fintype.equivFin (Candidate (family data b))
    exact ⟨_, relabel g e, sites.map (fun s => relabelSite s e), rootName,
      relabel_valid g good e, relabel_legal_sites g sites hs e,
      ((relabel_data g sites e).trans hdata).symm, relabel_markers g good sites hs b hm e⟩
  · rintro ⟨q,g,sites,rootName,good,legal,hdata,marker⟩
    subst data
    let data := sites.map (Site.support g)
    let f := family data b
    have exactFamily : f = Finset.univ.image g.cluster := recover_clusters g good sites b marker
    obtain ⟨inj, arcs, labels⟩ := recover_arcs_labels g good sites b marker
    let toCandidate (v : Fin q) : Candidate f :=
      ⟨g.cluster v, exactFamily.symm ▸ Finset.mem_image_of_mem g.cluster (Finset.mem_univ v)⟩
    have bij : Function.Bijective toCandidate := by
      constructor
      · intro u v eq
        exact inj (congrArg Subtype.val eq)
      · intro c
        have hit : c.val ∈ Finset.univ.image g.cluster :=
          Eq.mp (congrArg (fun h => c.val ∈ h) exactFamily) c.property
        obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hit
        exact ⟨v, Subtype.ext eq⟩
    let e := Equiv.ofBijective toCandidate bij
    let candidate := relabel g e
    have cg : candidate.valid := relabel_valid g good e
    refine ⟨candidate, rootName, root_cluster g good, cg, labels, ?_, ?_⟩
    · intro u v
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      exact (relabel_arc g e u v).trans (arcs u v)
    · intro c hc
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
      let t := relabelSite s e
      have valid : t.valid candidate := relabel_site_valid g s (legal s hs) e
      have supportEq : t.support candidate = s.support g := relabel_support g s e
      change (siteFromObservation candidate (s.support g)).valid candidate ∧
        (siteFromObservation candidate (s.support g)).support candidate = s.support g
      rw [← supportEq, site_from_observation candidate cg t valid]
      exact ⟨valid,rfl⟩

end ClusterMultiplicity
