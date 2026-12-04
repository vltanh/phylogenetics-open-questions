module

public import BinetCounts.Defs

@[expose] public section

namespace BinetCounts

/-- Expanding the flattened initial tree region recovers the actual network. -/
@[simp] theorem expand_topTree (n : Net) : n.topTree.expand = n := by
  cases n with
  | leaf a => rfl
  | fork l r => simp [Net.topTree, BTree.expand, expand_topTree l, expand_topTree r]
  | gall h lt rt low => rfl
termination_by sizeOf n

/-- The flattening stops exactly at leaf or gall roots. -/
theorem topTree_all_connected (n : Net) : n.topTree.All Net.ConnectedTop := by
  cases n with
  | leaf a => trivial
  | fork l r => simp [Net.topTree, BTree.All, topTree_all_connected l, topTree_all_connected r]
  | gall h lt rt low => trivial
termination_by sizeOf n

/-- The reverse substitution identity requires precisely connected root atoms. -/
theorem topTree_expand_of_all {t : BTree Net} (ht : t.All Net.ConnectedTop) :
    t.expand.topTree = t := by
  induction t with
  | leaf n =>
    cases n <;> simp_all [BTree.All, Net.ConnectedTop, BTree.expand, Net.topTree]
  | fork l r ihL ihR =>
    exact congrArg₂ BTree.fork (ihL ht.1) (ihR ht.2)

theorem topTree_expand_iff (t : BTree Net) :
    t.expand.topTree = t ↔ t.All Net.ConnectedTop := by
  constructor
  · intro h
    simpa only [h] using topTree_all_connected t.expand
  · exact topTree_expand_of_all

theorem topTree_eq_iff (n : Net) (t : BTree Net) :
    n.topTree = t ↔ t.expand = n ∧ t.All Net.ConnectedTop := by
  constructor
  · intro h
    subst t
    exact ⟨expand_topTree n, topTree_all_connected n⟩
  · rintro ⟨h, ht⟩
    rw [← h]
    exact topTree_expand_of_all ht

/-- Concrete ordinary-network presentations are in bijection with tree skeletons
whose decorations are precisely the connected root presentations. -/
def topTreeEquiv : Net ≃ {t : BTree Net // t.All Net.ConnectedTop} where
  toFun n := ⟨n.topTree, topTree_all_connected n⟩
  invFun t := t.val.expand
  left_inv := expand_topTree
  right_inv t := Subtype.ext (topTree_expand_of_all t.property)

theorem expand_injective_on_connected {s t : BTree Net}
    (hs : s.All Net.ConnectedTop) (ht : t.All Net.ConnectedTop)
    (h : s.expand = t.expand) : s = t := by
  rw [← topTree_expand_of_all hs, ← topTree_expand_of_all ht, h]

@[simp] theorem expandForest_topForest (xs : List Net) :
    expandForest (topForest xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [expandForest, topForest, List.map_cons] using congrArg (x :: ·) ih

theorem topForest_all_connected (xs : List Net) :
    ∀ t ∈ topForest xs, t.All Net.ConnectedTop := by
  intro t ht
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp ht
  exact topTree_all_connected n

theorem topForest_expandForest_of_all {xs : List (BTree Net)}
    (hxs : ∀ t ∈ xs, t.All Net.ConnectedTop) :
    topForest (expandForest xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.All Net.ConnectedTop := hxs x (by simp)
    have htail : ∀ t ∈ xs, t.All Net.ConnectedTop := fun t ht => hxs t (by simp [ht])
    simpa [expandForest, topForest, topTree_expand_of_all hx] using congrArg (x :: ·) (ih htail)

theorem topForest_expandForest_iff (xs : List (BTree Net)) :
    topForest (expandForest xs) = xs ↔ ∀ t ∈ xs, t.All Net.ConnectedTop := by
  constructor
  · intro h
    simpa only [h] using topForest_all_connected (expandForest xs)
  · exact topForest_expandForest_of_all

def topForestEquiv : List Net ≃
    {xs : List (BTree Net) // ∀ t ∈ xs, t.All Net.ConnectedTop} where
  toFun xs := ⟨topForest xs, topForest_all_connected xs⟩
  invFun xs := expandForest xs.val
  left_inv := expandForest_topForest
  right_inv xs := Subtype.ext (topForest_expandForest_of_all xs.property)

theorem all_iff_frontier {α : Type} (p : α → Prop) (t : BTree α) :
    t.All p ↔ ∀ x ∈ t.frontier, p x := by
  induction t with
  | leaf a => simp [BTree.All, BTree.frontier]
  | fork l r ihL ihR =>
    simp only [BTree.All, BTree.frontier, List.mem_append, ihL, ihR]
    aesop

/-- Actual leaf labels are preserved through the assembly equivalence. -/
theorem expand_labels (t : BTree Net) :
    t.expand.labels = t.frontier.flatMap Net.labels := by
  induction t <;> simp_all [BTree.expand, BTree.frontier, Net.labels, List.flatMap_append]

theorem mem_expand_taxa_iff (t : BTree Net) (a : ℕ) :
    a ∈ t.expand.taxa ↔ ∃ x ∈ t.frontier, a ∈ x.taxa := by
  simp [Net.taxa, expand_labels, List.mem_flatMap]

/-- Substitution at a tree-only fork creates no new reticulate binet. -/
theorem expand_rel_iff (t : BTree Net) (a b : ℕ) :
    t.expand.rel a b ↔ ∃ x ∈ t.frontier, x.rel a b := by
  induction t with
  | leaf n => simp [BTree.expand, BTree.frontier]
  | fork l r ihL ihR =>
    simp only [BTree.expand, Net.rel, BTree.frontier, List.mem_append, ihL, ihR]
    aesop

theorem topTree_rel_iff (n : Net) (a b : ℕ) :
    n.rel a b ↔ ∃ x ∈ n.topTree.frontier, x.rel a b := by
  simpa using expand_rel_iff n.topTree a b

/-- Distinct frontier atoms of a distinct-leaf assembly have disjoint leaf sets. -/
theorem frontier_labels_disjoint {t : BTree Net} (hn : t.expand.labels.Nodup)
    {x y : Net} (hx : x ∈ t.frontier) (hy : y ∈ t.frontier) (hne : x ≠ y) :
    List.Disjoint x.labels y.labels := by
  rw [expand_labels] at hn
  have hp := (List.nodup_flatMap.mp hn).2
  letI : Std.Symm (fun x y : Net => List.Disjoint x.labels y.labels) :=
    ⟨fun _ _ h => h.symm⟩
  exact hp.forall hx hy hne

theorem frontier_owner_unique {t : BTree Net} (hn : t.expand.labels.Nodup)
    {x y : Net} (hx : x ∈ t.frontier) (hy : y ∈ t.frontier)
    {a : ℕ} (ha : a ∈ x.taxa) (hb : a ∈ y.taxa) : x = y := by
  by_contra hne
  have hd := frontier_labels_disjoint hn hx hy hne
  exact List.disjoint_left.mp hd (by simpa [Net.taxa] using ha)
    (by simpa [Net.taxa] using hb)

mutual
  /-- Relation endpoints are actual leaves; this is derived from the root grammar. -/
  theorem rel_mem_labels (n : Net) {a b : ℕ} (h : n.rel a b) :
      a ∈ n.labels ∧ b ∈ n.labels := by
    cases n with
    | leaf x => simp [Net.rel] at h
    | fork l r =>
      rw [Net.rel] at h
      rcases h with h | h
      · obtain ⟨ha, hb⟩ := rel_mem_labels l h
        exact ⟨by simp [Net.labels, ha], by simp [Net.labels, hb]⟩
      · obtain ⟨ha, hb⟩ := rel_mem_labels r h
        exact ⟨by simp [Net.labels, ha], by simp [Net.labels, hb]⟩
    | gall head lt rt low =>
      rw [Net.rel] at h
      rcases h with h | h | h | h | ⟨ha, hb⟩
      · obtain ⟨ha, hb⟩ := rel_mem_labels head h
        exact ⟨by simp [Net.labels, ha], by simp [Net.labels, hb]⟩
      · obtain ⟨ha, hb⟩ := relList_mem_labels lt h
        exact ⟨by simp [Net.labels, ha], by simp [Net.labels, hb]⟩
      · obtain ⟨ha, hb⟩ := relList_mem_labels rt h
        exact ⟨by simp [Net.labels, ha], by simp [Net.labels, hb]⟩
      · obtain ⟨ha, hb⟩ := rel_mem_labels low h
        exact ⟨by simp [Net.labels, ha], by simp [Net.labels, hb]⟩
      · constructor
        · simp only [Side.taxa, List.mem_toFinset, List.mem_append] at ha
          simp only [Net.labels, List.mem_append]
          tauto
        · simp only [Net.taxa, List.mem_toFinset] at hb
          simp [Net.labels, hb]
  termination_by sizeOf n

  theorem relList_mem_labels (ns : List Net) {a b : ℕ} (h : relList ns a b) :
      a ∈ labelsList ns ∧ b ∈ labelsList ns := by
    cases ns with
    | nil => simp [relList] at h
    | cons n ns =>
      rw [relList] at h
      rcases h with h | h
      · obtain ⟨ha, hb⟩ := rel_mem_labels n h
        exact ⟨by simp [labelsList, ha], by simp [labelsList, hb]⟩
      · obtain ⟨ha, hb⟩ := relList_mem_labels ns h
        exact ⟨by simp [labelsList, ha], by simp [labelsList, hb]⟩
  termination_by sizeOf ns
end

theorem rel_mem_taxa (n : Net) {a b : ℕ} (h : n.rel a b) :
    a ∈ n.taxa ∧ b ∈ n.taxa := by
  simpa [Net.taxa] using rel_mem_labels n h

/-- No directed binet crosses two distinct connected-assembly atoms. -/
theorem no_cross_frontier_rel {t : BTree Net} (hn : t.expand.labels.Nodup)
    {x y : Net} (hx : x ∈ t.frontier) (hy : y ∈ t.frontier) (hne : x ≠ y)
    {a b : ℕ} (ha : a ∈ x.taxa) (hb : b ∈ y.taxa) :
    ¬ t.expand.rel a b ∧ ¬ t.expand.rel b a := by
  have one : ∀ {u v : ℕ}, u ∈ x.taxa → v ∈ y.taxa →
      ¬ t.expand.rel u v := by
    intro u v hu hv huv
    obtain ⟨z, hz, hzu⟩ := (expand_rel_iff t u v).mp huv
    obtain ⟨huz, hvz⟩ := rel_mem_taxa z hzu
    have hxz := frontier_owner_unique hn hx hz hu huz
    have hyz := frontier_owner_unique hn hy hz hv hvz
    exact hne (hxz.trans hyz.symm)
  refine ⟨one ha hb, ?_⟩
  intro hba
  obtain ⟨z, hz, hzb⟩ := (expand_rel_iff t b a).mp hba
  obtain ⟨hbz, haz⟩ := rel_mem_taxa z hzb
  have hxz := frontier_owner_unique hn hx hz ha haz
  have hyz := frontier_owner_unique hn hy hz hb hbz
  exact hne (hxz.trans hyz.symm)

/-- An undirected reticulate-binet path cannot leave its unique frontier atom. -/
theorem path_stays_in_frontier {t : BTree Net} (hn : t.expand.labels.Nodup)
    {x : Net} (hx : x ∈ t.frontier) {a b : ℕ} (ha : a ∈ x.taxa)
    (hp : Relation.ReflTransGen (fun u v => t.expand.rel u v ∨ t.expand.rel v u) a b) :
    b ∈ x.taxa := by
  induction hp with
  | refl => exact ha
  | @tail c d hpath hedge ih =>
    rcases hedge with hcd | hdc
    · obtain ⟨z, hz, hrel⟩ := (expand_rel_iff t c d).mp hcd
      obtain ⟨hcz, hdz⟩ := rel_mem_taxa z hrel
      have heq := frontier_owner_unique hn hx hz ih hcz
      simpa only [heq] using hdz
    · obtain ⟨z, hz, hrel⟩ := (expand_rel_iff t d c).mp hdc
      obtain ⟨hdz, hcz⟩ := rel_mem_taxa z hrel
      have heq := frontier_owner_unique hn hx hz ih hcz
      simpa only [heq] using hdz

theorem labels_nonempty (n : Net) : ∃ a, a ∈ n.labels := by
  cases n with
  | leaf a => exact ⟨a, by simp [Net.labels]⟩
  | fork l r =>
    obtain ⟨a, ha⟩ := labels_nonempty l
    exact ⟨a, by simp [Net.labels, ha]⟩
  | gall h lt rt b =>
    obtain ⟨a, ha⟩ := labels_nonempty h
    exact ⟨a, by simp [Net.labels, ha]⟩
termination_by sizeOf n

theorem gall_taxa (h : Net) (lt rt : List Net) (low : Net) :
    (Net.gall h lt rt low).taxa = (Side.mk h lt rt).taxa ∪ low.taxa := by
  ext a
  simp [Net.taxa, Side.taxa, Net.labels, List.mem_append, or_assoc]

/-- Every leaf or gall root is connected in the undirected reticulate-binet graph.
In a gall, the high--bottom complete bipartite relation gives paths of length at most two. -/
theorem connected_top_path (n : Net) (hn : n.ConnectedTop) {a b : ℕ}
    (ha : a ∈ n.taxa) (hb : b ∈ n.taxa) :
    Relation.ReflTransGen (fun u v => n.rel u v ∨ n.rel v u) a b := by
  cases n with
  | leaf c =>
    have hac : a = c := by simpa [Net.taxa, Net.labels] using ha
    have hbc : b = c := by simpa [Net.taxa, Net.labels] using hb
    subst a
    subst b
    exact .refl
  | fork l r => exact False.elim hn
  | gall h lt rt low =>
    have cross : ∀ u ∈ (Side.mk h lt rt).taxa, ∀ v ∈ low.taxa,
        (Net.gall h lt rt low).rel u v := by
      intro u hu v hv
      rw [Net.rel]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv⟩)))
    obtain ⟨z, hz⟩ := labels_nonempty low
    have hzlow : z ∈ low.taxa := by simpa [Net.taxa] using hz
    obtain ⟨w, hw⟩ := labels_nonempty h
    have hwhigh : w ∈ (Side.mk h lt rt).taxa := by simp [Side.taxa, hw]
    rw [gall_taxa, Finset.mem_union] at ha hb
    let adj (u v : ℕ) := (Net.gall h lt rt low).rel u v ∨ (Net.gall h lt rt low).rel v u
    have forward u hu v hv : Relation.ReflTransGen adj u v :=
      Relation.ReflTransGen.single (Or.inl (cross u hu v hv))
    have reverse u hu v hv : Relation.ReflTransGen adj v u :=
      Relation.ReflTransGen.single (Or.inr (cross u hu v hv))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (forward a ha z hzlow).trans (reverse b hb z hzlow)
    · exact forward a ha b hb
    · exact reverse b hb a ha
    · exact (reverse w hwhigh a ha).trans (forward w hwhigh b hb)

/-- The connected components of an actual distinct-leaf expansion are exactly its
connected frontier atoms, not just formal labels in a counting recurrence. -/
theorem frontier_components_iff {t : BTree Net} (hn : t.expand.labels.Nodup)
    (ht : t.All Net.ConnectedTop) {a b : ℕ} (ha : a ∈ t.expand.taxa) :
    Relation.ReflTransGen (fun u v => t.expand.rel u v ∨ t.expand.rel v u) a b ↔
      ∃ x ∈ t.frontier, a ∈ x.taxa ∧ b ∈ x.taxa := by
  constructor
  · intro hp
    obtain ⟨x, hx, hax⟩ := (mem_expand_taxa_iff t a).mp ha
    exact ⟨x, hx, hax, path_stays_in_frontier hn hx hax hp⟩
  · rintro ⟨x, hx, hax, hbx⟩
    have hxtop := (all_iff_frontier Net.ConnectedTop t).mp ht x hx
    have hp := connected_top_path x hxtop hax hbx
    refine Relation.ReflTransGen.mono (fun u v h => ?_) a b hp
    rcases h with huv | hvu
    · exact Or.inl ((expand_rel_iff t u v).mpr ⟨x, hx, huv⟩)
    · exact Or.inr ((expand_rel_iff t v u).mpr ⟨x, hx, hvu⟩)

/-- Direct form for a standard network presentation. -/
theorem topTree_components_iff {n : Net} (hn : n.labels.Nodup)
    {a b : ℕ} (ha : a ∈ n.taxa) :
    Relation.ReflTransGen (fun u v => n.rel u v ∨ n.rel v u) a b ↔
      ∃ x ∈ n.topTree.frontier, a ∈ x.taxa ∧ b ∈ x.taxa := by
  simpa using frontier_components_iff (t := n.topTree)
    (by simpa using hn) (topTree_all_connected n) (by simpa using ha)

/-- A nonempty disjoint parallel union has no nontrivial complete oriented cut.
This is a graph statement, independent of the network encoding. -/
theorem parallel_union_no_serial_cut (E : ℕ → ℕ → Prop)
    (A B L R : Finset ℕ) (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hL : L.Nonempty) (hR : R.Nonempty)
    (hcover : L ∪ R = A ∪ B)
    (hedge : ∀ u v, E u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    ¬ (∀ u ∈ L, ∀ v ∈ R, E u v) := by
  intro hcut
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  have hlr := hedge l r (hcut l hl r hr)
  have hd : ∀ x, x ∈ A → x ∈ B → False := fun x hxA hxB =>
    Finset.disjoint_left.mp hAB hxA hxB
  rcases hlr with ⟨hlA, hrA⟩ | ⟨hlB, hrB⟩
  · obtain ⟨b, hb⟩ := hB
    have hbLR : b ∈ L ∨ b ∈ R := by
      have : b ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hb)
      rw [← hcover] at this
      exact Finset.mem_union.mp this
    rcases hbLR with hbL | hbR
    · rcases hedge b r (hcut b hbL r hr) with ⟨hbA, _⟩ | ⟨_, hrB⟩
      · exact hd b hbA hb
      · exact hd r hrA hrB
    · rcases hedge l b (hcut l hl b hbR) with ⟨_, hbA⟩ | ⟨hlB, _⟩
      · exact hd b hbA hb
      · exact hd l hlA hlB
  · obtain ⟨a, ha⟩ := hA
    have haLR : a ∈ L ∨ a ∈ R := by
      have : a ∈ A ∪ B := Finset.mem_union.mpr (Or.inl ha)
      rw [← hcover] at this
      exact Finset.mem_union.mp this
    rcases haLR with haL | haR
    · rcases hedge a r (hcut a haL r hr) with ⟨_, hrA⟩ | ⟨haB, _⟩
      · exact hd r hrA hrB
      · exact hd a ha haB
    · rcases hedge l a (hcut l hl a haR) with ⟨hlA, _⟩ | ⟨_, haB⟩
      · exact hd l hlA hlB
      · exact hd a ha haB

/-- The root fork in an actual distinct-leaf network is series-atomic at the
binet-relation level: a nontrivial complete high-to-low partition is impossible. -/
theorem fork_no_serial_cut (l r : Net) (hn : (Net.fork l r).labels.Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty)
    (hcover : L ∪ R = (Net.fork l r).taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R, (Net.fork l r).rel u v) := by
  have hd : Disjoint l.taxa r.taxa := by
    have hdList : List.Disjoint l.labels r.labels :=
      List.Nodup.disjoint (by simpa [Net.labels] using hn)
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact List.disjoint_left.mp hdList (by simpa [Net.taxa] using ha)
      (by simpa [Net.taxa] using hb)
  have hlN : l.taxa.Nonempty := by
    obtain ⟨a, ha⟩ := labels_nonempty l
    exact ⟨a, by simpa [Net.taxa] using ha⟩
  have hrN : r.taxa.Nonempty := by
    obtain ⟨a, ha⟩ := labels_nonempty r
    exact ⟨a, by simpa [Net.taxa] using ha⟩
  apply parallel_union_no_serial_cut (Net.fork l r).rel l.taxa r.taxa L R
    hd hlN hrN hL hR
  · simpa [Net.taxa, Net.labels, List.toFinset_append] using hcover
  · intro u v huv
    rw [Net.rel] at huv
    rcases huv with huv | huv
    · exact Or.inl (rel_mem_taxa l huv)
    · exact Or.inr (rel_mem_taxa r huv)

/-- Every series-atomic ordinary network has no nontrivial oriented series cut. -/
theorem series_atom_no_serial_cut (n : Net) (hatom : n.SeriesAtom) (hn : n.labels.Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = n.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R, n.rel u v) := by
  cases n with
  | leaf a =>
    intro h
    obtain ⟨u, hu⟩ := hL
    obtain ⟨v, hv⟩ := hR
    simpa [Net.rel] using h u hu v hv
  | fork l r => exact fork_no_serial_cut l r hn L R hL hR hcover
  | gall h lt rt low => exact False.elim hatom

/-- The root-side analogue. Nonempty side lists give a genuine parallel separation;
a singleton side is atomic exactly when its head network is series-atomic. -/
theorem side_atom_no_serial_cut (s : Side) (hatom : s.SeriesAtom)
    (hn : (s.head.labels ++ labelsList s.leftTail ++ labelsList s.right).Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = s.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R,
      s.head.rel u v ∨ relList s.leftTail u v ∨ relList s.right u v) := by
  classical
  by_cases hlt : s.leftTail = []
  · by_cases hrt : s.right = []
    · have hhead : s.head.SeriesAtom := by simpa [Side.SeriesAtom, hlt, hrt] using hatom
      have hnhead : s.head.labels.Nodup := by simpa [hlt, hrt, labelsList] using hn
      have hcoverhead : L ∪ R = s.head.taxa := by
        simpa [Side.taxa, Net.taxa, hlt, hrt, labelsList] using hcover
      simpa [hlt, hrt, relList] using
        series_atom_no_serial_cut s.head hhead hnhead L R hL hR hcoverhead
    · have htail : (labelsList s.leftTail ++ labelsList s.right).toFinset.Nonempty := by
        cases hs : s.right with
        | nil => exact False.elim (hrt hs)
        | cons n ns =>
          obtain ⟨a, ha⟩ := labels_nonempty n
          exact ⟨a, by simp [hs, labelsList, ha]⟩
      have hhead : s.head.taxa.Nonempty := by
        obtain ⟨a, ha⟩ := labels_nonempty s.head
        exact ⟨a, by simpa [Net.taxa] using ha⟩
      have hd : Disjoint s.head.taxa (labelsList s.leftTail ++ labelsList s.right).toFinset := by
        have hdL := List.Nodup.disjoint (show (s.head.labels ++ (labelsList s.leftTail ++ labelsList s.right)).Nodup by simpa only [List.append_assoc] using hn)
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact List.disjoint_left.mp hdL (by simpa [Net.taxa] using ha)
          (by simpa using hb)
      apply parallel_union_no_serial_cut
        (fun u v => s.head.rel u v ∨ relList s.leftTail u v ∨ relList s.right u v)
        s.head.taxa (labelsList s.leftTail ++ labelsList s.right).toFinset L R
        hd hhead htail hL hR
      · simpa [Side.taxa, Net.taxa, List.toFinset_append] using hcover
      · intro u v huv
        rcases huv with h | h | h
        · exact Or.inl (rel_mem_taxa s.head h)
        · obtain ⟨hu, hv⟩ := relList_mem_labels s.leftTail h
          exact Or.inr ⟨by simp [hu], by simp [hv]⟩
        · obtain ⟨hu, hv⟩ := relList_mem_labels s.right h
          exact Or.inr ⟨by simp [hu], by simp [hv]⟩
  · have htail : (labelsList s.leftTail ++ labelsList s.right).toFinset.Nonempty := by
      cases hs : s.leftTail with
      | nil => exact False.elim (hlt hs)
      | cons n ns =>
        obtain ⟨a, ha⟩ := labels_nonempty n
        exact ⟨a, by simp [hs, labelsList, ha]⟩
    have hhead : s.head.taxa.Nonempty := by
      obtain ⟨a, ha⟩ := labels_nonempty s.head
      exact ⟨a, by simpa [Net.taxa] using ha⟩
    have hd : Disjoint s.head.taxa (labelsList s.leftTail ++ labelsList s.right).toFinset := by
      have hdL := List.Nodup.disjoint (show (s.head.labels ++ (labelsList s.leftTail ++ labelsList s.right)).Nodup by simpa only [List.append_assoc] using hn)
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact List.disjoint_left.mp hdL (by simpa [Net.taxa] using ha)
        (by simpa using hb)
    apply parallel_union_no_serial_cut
      (fun u v => s.head.rel u v ∨ relList s.leftTail u v ∨ relList s.right u v)
      s.head.taxa (labelsList s.leftTail ++ labelsList s.right).toFinset L R
      hd hhead htail hL hR
    · simpa [Side.taxa, Net.taxa, List.toFinset_append] using hcover
    · intro u v huv
      rcases huv with h | h | h
      · exact Or.inl (rel_mem_taxa s.head h)
      · obtain ⟨hu, hv⟩ := relList_mem_labels s.leftTail h
        exact Or.inr ⟨by simp [hu], by simp [hv]⟩
      · obtain ⟨hu, hv⟩ := relList_mem_labels s.right h
        exact Or.inr ⟨by simp [hu], by simp [hv]⟩

end BinetCounts
