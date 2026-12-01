import BinaryUltrametricDeletion.Tree
import BinaryUltrametricDeletion.Network

/-!
# Literal finite graph realization of the positive binary tree

Vertices are tree positions, represented recursively by a root and a disjoint
sum of the two child vertex sets.  Arcs are given by the actual parent map.
Their weights are differences of half-heights.  The final theorem proves
equality of the entire up-down distance set with the prescribed singleton.
No distance condition is assumed as part of the graph construction.

-/

noncomputable section

namespace BinaryUltrametricDeletion

namespace DirectedPath

def rename {V W : Type*} {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (hf : ∀ u v, E u v → F (f u) (f v)) {a : V} :
    {b : V} → DirectedPath E a b → DirectedPath F (f a) (f b)
  | _, .nil => .nil
  | _, .snoc p e => .snoc (p.rename f hf) (hf _ _ e)

end DirectedPath

namespace HeightTree

variable {α : Type*} [DecidableEq α]

/-- Every constructor contributes one actual vertex. -/
abbrev TreeVertex : HeightTree α → Type
  | .leaf _ => Unit
  | .fork _ l r => Unit ⊕ (TreeVertex l ⊕ TreeVertex r)

instance treeVertexFintype (t : HeightTree α) : Fintype (TreeVertex t) := by
  induction t with
  | leaf a => exact inferInstanceAs (Fintype Unit)
  | fork h l r ihl ihr =>
      letI : Fintype (TreeVertex l) := ihl
      letI : Fintype (TreeVertex r) := ihr
      exact inferInstanceAs (Fintype (Unit ⊕ (TreeVertex l ⊕ TreeVertex r)))

instance treeVertexDecidableEq (t : HeightTree α) : DecidableEq (TreeVertex t) :=
  Classical.decEq _

def treeRoot : (t : HeightTree α) → TreeVertex t
  | .leaf _ => ()
  | .fork _ _ _ => .inl ()

@[simp] theorem treeRoot_fork (h : ℕ) (l r : HeightTree α) :
    treeRoot (.fork h l r) = Sum.inl () := rfl

def vertexHeight : (t : HeightTree α) → TreeVertex t → ℕ
  | .leaf _, _ => 0
  | .fork h _ _, .inl _ => h
  | .fork _ l _, .inr (.inl v) => vertexHeight l v
  | .fork _ _ r, .inr (.inr v) => vertexHeight r v

def vertexRank : (t : HeightTree α) → TreeVertex t → ℕ
  | .leaf _, _ => 0
  | .fork _ _ _, .inl _ => 0
  | .fork _ l _, .inr (.inl v) => vertexRank l v + 1
  | .fork _ _ r, .inr (.inr v) => vertexRank r v + 1

def treeParent : (t : HeightTree α) → TreeVertex t → TreeVertex t
  | .leaf _, _ => ()
  | .fork _ _ _, .inl _ => .inl ()
  | .fork _ l _, .inr (.inl v) =>
      if v = treeRoot l then .inl () else .inr (.inl (treeParent l v))
  | .fork _ _ r, .inr (.inr v) =>
      if v = treeRoot r then .inl () else .inr (.inr (treeParent r v))

def treeEdge (t : HeightTree α) (u v : TreeVertex t) : Prop :=
  v ≠ treeRoot t ∧ u = treeParent t v

@[simp] theorem vertexHeight_root (t : HeightTree α) :
    vertexHeight t (treeRoot t) = t.rootHeight := by cases t <;> rfl

@[simp] theorem vertexRank_root (t : HeightTree α) :
    vertexRank t (treeRoot t) = 0 := by cases t <;> rfl

@[simp] theorem treeParent_root (t : HeightTree α) :
    treeParent t (treeRoot t) = treeRoot t := by cases t <;> rfl

@[simp] theorem treeEdge_not_root (t : HeightTree α) (v : TreeVertex t) :
    ¬ treeEdge t v (treeRoot t) := by simp [treeEdge]

theorem treeEdge_unique_parent (t : HeightTree α) (a b v : TreeVertex t)
    (ha : treeEdge t a v) (hb : treeEdge t b v) : a = b :=
  ha.2.trans hb.2.symm

theorem parent_rank_lt (t : HeightTree α) (v : TreeVertex t)
    (hv : v ≠ treeRoot t) : vertexRank t (treeParent t v) < vertexRank t v := by
  revert v hv
  induction t with
  | leaf a => intro v hv; cases v; exact (hv rfl).elim
  | fork h l r ihl ihr =>
      intro v hv
      rcases v with ⟨⟩ | (v | v)
      · exact (hv rfl).elim
      · by_cases hr : v = treeRoot l
        · simp [treeParent, hr, vertexRank]
        · have hh := ihl v hr
          simpa [treeParent, hr, vertexRank] using Nat.add_lt_add_right hh 1
      · by_cases hr : v = treeRoot r
        · simp [treeParent, hr, vertexRank]
        · have hh := ihr v hr
          simpa [treeParent, hr, vertexRank] using Nat.add_lt_add_right hh 1

theorem treeEdge_rank (t : HeightTree α) (u v : TreeVertex t)
    (he : treeEdge t u v) : vertexRank t u < vertexRank t v := by
  rw [he.2]
  exact parent_rank_lt t v he.1

theorem parent_height_lt (t : HeightTree α) (ht : t.WellFormed)
    (v : TreeVertex t) (hv : v ≠ treeRoot t) :
    vertexHeight t v < vertexHeight t (treeParent t v) := by
  revert ht v hv
  induction t with
  | leaf a => intro ht v hv; cases v; exact (hv rfl).elim
  | fork h l r ihl ihr =>
      intro ht v hv
      rcases v with ⟨⟩ | (v | v)
      · exact (hv rfl).elim
      · by_cases hr : v = treeRoot l
        · simpa [treeParent, hr, vertexHeight] using ht.2.2.1
        · simpa [treeParent, hr, vertexHeight] using ihl ht.1 v hr
      · by_cases hr : v = treeRoot r
        · simpa [treeParent, hr, vertexHeight] using ht.2.2.2.1
        · simpa [treeParent, hr, vertexHeight] using ihr ht.2.1 v hr

theorem treeEdge_height (t : HeightTree α) (ht : t.WellFormed)
    (u v : TreeVertex t) (he : treeEdge t u v) :
    vertexHeight t v < vertexHeight t u := by
  rw [he.2]
  exact parent_height_lt t ht v he.1

@[simp] theorem edge_root_left (h : ℕ) (l r : HeightTree α) (v : TreeVertex l) :
    treeEdge (.fork h l r) (.inl ()) (.inr (.inl v)) ↔ v = treeRoot l := by
  by_cases hv : v = treeRoot l <;> simp [treeEdge, treeParent, hv]

@[simp] theorem edge_root_right (h : ℕ) (l r : HeightTree α) (v : TreeVertex r) :
    treeEdge (.fork h l r) (.inl ()) (.inr (.inr v)) ↔ v = treeRoot r := by
  by_cases hv : v = treeRoot r <;> simp [treeEdge, treeParent, hv]

@[simp] theorem edge_left_left (h : ℕ) (l r : HeightTree α)
    (u v : TreeVertex l) :
    treeEdge (.fork h l r) (.inr (.inl u)) (.inr (.inl v)) ↔ treeEdge l u v := by
  by_cases hv : v = treeRoot l <;> simp [treeEdge, treeParent, hv]

@[simp] theorem edge_right_right (h : ℕ) (l r : HeightTree α)
    (u v : TreeVertex r) :
    treeEdge (.fork h l r) (.inr (.inr u)) (.inr (.inr v)) ↔ treeEdge r u v := by
  by_cases hv : v = treeRoot r <;> simp [treeEdge, treeParent, hv]

@[simp] theorem edge_left_right (h : ℕ) (l r : HeightTree α)
    (u : TreeVertex l) (v : TreeVertex r) :
    ¬ treeEdge (.fork h l r) (.inr (.inl u)) (.inr (.inr v)) := by
  by_cases hv : v = treeRoot r <;> simp [treeEdge, treeParent, hv]

@[simp] theorem edge_right_left (h : ℕ) (l r : HeightTree α)
    (u : TreeVertex r) (v : TreeVertex l) :
    ¬ treeEdge (.fork h l r) (.inr (.inr u)) (.inr (.inl v)) := by
  by_cases hv : v = treeRoot l <;> simp [treeEdge, treeParent, hv]

def vertexLabel : (t : HeightTree α) → TreeVertex t → Option α
  | .leaf a, _ => some a
  | .fork _ _ _, .inl _ => none
  | .fork _ l _, .inr (.inl v) => vertexLabel l v
  | .fork _ _ r, .inr (.inr v) => vertexLabel r v

def leafVertex : (t : HeightTree α) → {x // x ∈ t.leaves} → TreeVertex t
  | .leaf _, _ => ()
  | .fork _ l r, x =>
      if hx : x.val ∈ l.leaves then .inr (.inl (leafVertex l ⟨x.val, hx⟩))
      else .inr (.inr (leafVertex r
        ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩))

theorem label_leafVertex (t : HeightTree α) (x : {x // x ∈ t.leaves}) :
    vertexLabel t (leafVertex t x) = some x.val := by
  revert x
  induction t with
  | leaf a =>
      intro x
      have hx : x.val = a := Finset.mem_singleton.mp x.property
      simp [vertexLabel, leafVertex, hx]
  | fork h l r ihl ihr =>
      intro x
      by_cases hx : x.val ∈ l.leaves
      · simpa [leafVertex, hx, vertexLabel] using ihl ⟨x.val, hx⟩
      · simpa [leafVertex, hx, vertexLabel] using
          ihr ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩

theorem leafVertex_injective (t : HeightTree α) : Function.Injective (leafVertex t) := by
  intro x y hxy
  apply Subtype.ext
  have hh := congrArg (vertexLabel t) hxy
  simpa only [label_leafVertex, Option.some.injEq] using hh

theorem height_leafVertex (t : HeightTree α) (x : {x // x ∈ t.leaves}) :
    vertexHeight t (leafVertex t x) = 0 := by
  revert x
  induction t with
  | leaf a => intro x; rfl
  | fork h l r ihl ihr =>
      intro x
      by_cases hx : x.val ∈ l.leaves
      · simpa [leafVertex, hx, vertexHeight] using ihl ⟨x.val, hx⟩
      · simpa [leafVertex, hx, vertexHeight] using
          ihr ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩

theorem leafVertex_terminal (t : HeightTree α) (x : {x // x ∈ t.leaves})
    (v : TreeVertex t) : ¬ treeEdge t (leafVertex t x) v := by
  revert x v
  induction t with
  | leaf a => intro x v; cases v; simp [treeEdge, treeRoot]
  | fork h l r ihl ihr =>
      intro x v
      by_cases hx : x.val ∈ l.leaves
      · rcases v with ⟨⟩ | (v | v)
        · simp [treeEdge, treeRoot]
        · simpa [leafVertex, hx] using ihl ⟨x.val, hx⟩ v
        · simp [leafVertex, hx]
      · rcases v with ⟨⟩ | (v | v)
        · simp [treeEdge, treeRoot]
        · simp [leafVertex, hx]
        · simpa [leafVertex, hx] using
            ihr ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩ v

def treeLength (t : HeightTree α) (u v : TreeVertex t) : ℝ :=
  ((vertexHeight t u : ℝ) - (vertexHeight t v : ℝ)) / 2

theorem treeLength_pos (t : HeightTree α) (ht : t.WellFormed)
    (u v : TreeVertex t) (he : treeEdge t u v) : 0 < treeLength t u v := by
  unfold treeLength
  exact div_pos (sub_pos.mpr (by exact_mod_cast treeEdge_height t ht u v he))
    (by norm_num)

theorem treePath_weight (t : HeightTree α) {u v : TreeVertex t}
    (p : DirectedPath (treeEdge t) u v) :
    p.weight (treeLength t) =
      ((vertexHeight t u : ℝ) - (vertexHeight t v : ℝ)) / 2 := by
  induction p with
  | nil => simp [DirectedPath.weight]
  | snoc p e ih => rw [DirectedPath.weight, ih]; unfold treeLength; ring

def treeDAG (t : HeightTree α) (ht : t.WellFormed) :
    WeightedRootedDAG (TreeVertex t) {x // x ∈ t.leaves} where
  edge := treeEdge t
  root := treeRoot t
  rank := vertexRank t
  rank_strict := treeEdge_rank t
  root_no_parent := treeEdge_not_root t
  parent_exists := fun v hv => ⟨treeParent t v, hv, rfl⟩
  length := treeLength t
  length_nonneg := fun u v he => (treeLength_pos t ht u v he).le
  leaf := leafVertex t
  leaf_injective := leafVertex_injective t
  leaf_terminal := leafVertex_terminal t
  height := (t.rootHeight : ℝ) / 2
  equidistant := by
    intro x p
    rw [treePath_weight, vertexHeight_root, height_leafVertex]
    simp

theorem treeDAG_unique_parent (t : HeightTree α) (ht : t.WellFormed) :
    (treeDAG t ht).UniqueParent := treeEdge_unique_parent t

/-- The structural ancestor order on the actual finite vertex set. -/
def treeAncestor : (t : HeightTree α) → TreeVertex t → TreeVertex t → Prop
  | .leaf _, _, _ => True
  | .fork _ _ _, .inl _, _ => True
  | .fork _ l _, .inr (.inl u), .inr (.inl v) => treeAncestor l u v
  | .fork _ _ r, .inr (.inr u), .inr (.inr v) => treeAncestor r u v
  | .fork _ _ _, _, _ => False

@[simp] theorem treeAncestor_root (t : HeightTree α) (v : TreeVertex t) :
    treeAncestor t (treeRoot t) v := by cases t <;> trivial

theorem treeAncestor_refl (t : HeightTree α) (v : TreeVertex t) :
    treeAncestor t v v := by
  revert v
  induction t with
  | leaf a => intro v; trivial
  | fork h l r ihl ihr =>
      intro v
      rcases v with ⟨⟩ | (v | v)
      · trivial
      · exact ihl v
      · exact ihr v

theorem treeAncestor_trans (t : HeightTree α) (u v w : TreeVertex t) :
    treeAncestor t u v → treeAncestor t v w → treeAncestor t u w := by
  revert u v w
  induction t with
  | leaf a => intro u v w; simp [treeAncestor]
  | fork h l r ihl ihr =>
      intro u v w
      rcases u with ⟨⟩ | (u | u) <;> rcases v with ⟨⟩ | (v | v) <;>
        rcases w with ⟨⟩ | (w | w) <;>
          simp only [treeAncestor, true_implies, false_implies, implies_true]
      all_goals first | trivial | exact ihl _ _ _ | exact ihr _ _ _

theorem treeAncestor_parent (t : HeightTree α) (v : TreeVertex t) :
    treeAncestor t (treeParent t v) v := by
  revert v
  induction t with
  | leaf a => intro v; trivial
  | fork h l r ihl ihr =>
      intro v
      rcases v with ⟨⟩ | (v | v)
      · trivial
      · by_cases hv : v = treeRoot l
        · simp [treeParent, hv, treeAncestor]
        · simpa [treeParent, hv, treeAncestor] using ihl v
      · by_cases hv : v = treeRoot r
        · simp [treeParent, hv, treeAncestor]
        · simpa [treeParent, hv, treeAncestor] using ihr v

theorem treePath_ancestor (t : HeightTree α) {u v : TreeVertex t}
    (p : DirectedPath (treeEdge t) u v) : treeAncestor t u v := by
  induction p with
  | nil => exact treeAncestor_refl t _
  | snoc p e ih =>
      apply treeAncestor_trans t _ _ _ ih
      rw [e.2]
      exact treeAncestor_parent t _

theorem treeAncestor_path (t : HeightTree α) (u v : TreeVertex t)
    (ha : treeAncestor t u v) : Nonempty (DirectedPath (treeEdge t) u v) := by
  revert u v ha
  induction t with
  | leaf a => intro u v ha; cases u; cases v; exact ⟨.nil⟩
  | fork h l r ihl ihr =>
      intro u v ha
      rcases u with ⟨⟩ | (u | u) <;> rcases v with ⟨⟩ | (v | v)
      · exact ⟨.nil⟩
      · obtain ⟨p⟩ := ihl (treeRoot l) v (treeAncestor_root l v)
        let q := p.rename (fun z => Sum.inr (Sum.inl z))
          (fun a b e => (edge_left_left h l r a b).mpr e)
        let e : treeEdge (.fork h l r) (.inl ()) (.inr (.inl (treeRoot l))) :=
          (edge_root_left h l r _).mpr rfl
        exact ⟨(DirectedPath.nil.snoc e).comp q⟩
      · obtain ⟨p⟩ := ihr (treeRoot r) v (treeAncestor_root r v)
        let q := p.rename (fun z => Sum.inr (Sum.inr z))
          (fun a b e => (edge_right_right h l r a b).mpr e)
        let e : treeEdge (.fork h l r) (.inl ()) (.inr (.inr (treeRoot r))) :=
          (edge_root_right h l r _).mpr rfl
        exact ⟨(DirectedPath.nil.snoc e).comp q⟩
      · exact ha.elim
      · obtain ⟨p⟩ := ihl u v ha
        exact ⟨p.rename (fun z => Sum.inr (Sum.inl z))
          (fun a b e => (edge_left_left h l r a b).mpr e)⟩
      · exact ha.elim
      · exact ha.elim
      · exact ha.elim
      · obtain ⟨p⟩ := ihr u v ha
        exact ⟨p.rename (fun z => Sum.inr (Sum.inr z))
          (fun a b e => (edge_right_right h l r a b).mpr e)⟩

theorem treeDAG_ancestor_iff (t : HeightTree α) (ht : t.WellFormed)
    (u v : TreeVertex t) :
    (treeDAG t ht).Ancestor u v ↔ treeAncestor t u v := by
  let N := treeDAG t ht
  constructor
  · intro ha
    obtain ⟨p⟩ := N.exists_selected_path ha
    exact treePath_ancestor t (p.map (fun a b e => N.selectedEdge_edge e))
  · intro ha
    obtain ⟨p⟩ := treeAncestor_path t u v ha
    exact N.selected_path_ancestor
      (p.map (fun a b e => N.edge_selected_of_unique_parent (treeDAG_unique_parent t ht) e))

def treeLCA : (t : HeightTree α) → TreeVertex t → TreeVertex t → TreeVertex t
  | .leaf _, _, _ => ()
  | .fork _ l r, u, v =>
    match u, v with
    | .inr (.inl u), .inr (.inl v) => .inr (.inl (treeLCA l u v))
    | .inr (.inr u), .inr (.inr v) => .inr (.inr (treeLCA r u v))
    | _, _ => .inl ()

theorem treeLCA_left (t : HeightTree α) (u v : TreeVertex t) :
    treeAncestor t (treeLCA t u v) u := by
  revert u v
  induction t with
  | leaf a => intro u v; trivial
  | fork h l r ihl ihr =>
      intro u v
      rcases u with ⟨⟩ | (u | u) <;> rcases v with ⟨⟩ | (v | v) <;>
        simp only [treeLCA, treeAncestor]
      all_goals first | trivial | exact ihl _ _ | exact ihr _ _

theorem treeLCA_right (t : HeightTree α) (u v : TreeVertex t) :
    treeAncestor t (treeLCA t u v) v := by
  revert u v
  induction t with
  | leaf a => intro u v; trivial
  | fork h l r ihl ihr =>
      intro u v
      rcases u with ⟨⟩ | (u | u) <;> rcases v with ⟨⟩ | (v | v) <;>
        simp only [treeLCA, treeAncestor]
      all_goals first | trivial | exact ihl _ _ | exact ihr _ _

theorem treeLCA_greatest (t : HeightTree α) (w u v : TreeVertex t) :
    treeAncestor t w u → treeAncestor t w v → treeAncestor t w (treeLCA t u v) := by
  revert w u v
  induction t with
  | leaf a => intro w u v; simp [treeAncestor]
  | fork h l r ihl ihr =>
      intro w u v
      rcases w with ⟨⟩ | (w | w) <;> rcases u with ⟨⟩ | (u | u) <;>
        rcases v with ⟨⟩ | (v | v) <;>
          simp only [treeLCA, treeAncestor, true_implies, false_implies, implies_true]
      all_goals first | trivial | exact ihl _ _ _ | exact ihr _ _ _

theorem treeDAG_lca (t : HeightTree α) (ht : t.WellFormed) (u v : TreeVertex t) :
    (treeDAG t ht).lca u v = treeLCA t u v := by
  let N := treeDAG t ht
  have hl := N.lca_spec u v
  have htleft : N.Ancestor (treeLCA t u v) u :=
    (treeDAG_ancestor_iff t ht _ _).mpr (treeLCA_left t u v)
  have htright : N.Ancestor (treeLCA t u v) v :=
    (treeDAG_ancestor_iff t ht _ _).mpr (treeLCA_right t u v)
  have hlow : N.Ancestor (treeLCA t u v) (N.lca u v) :=
    N.ancestor_lca htleft htright
  have hhigh : N.Ancestor (N.lca u v) (treeLCA t u v) :=
    (treeDAG_ancestor_iff t ht _ _).mpr
      (treeLCA_greatest t _ u v
        ((treeDAG_ancestor_iff t ht _ _).mp hl.1)
        ((treeDAG_ancestor_iff t ht _ _).mp hl.2.1))
  exact N.ancestor_eq_of_rank_le hhigh (N.ancestor_rank_le hlow)

theorem treeDAG_depth (t : HeightTree α) (ht : t.WellFormed) (v : TreeVertex t) :
    (treeDAG t ht).depth v =
      ((t.rootHeight : ℝ) - (vertexHeight t v : ℝ)) / 2 := by
  let N := treeDAG t ht
  let path := N.rootPath v
  let includeEdge := fun (a b : TreeVertex t) (e : N.selectedEdge a b) =>
    N.selectedEdge_edge e
  have hp := treePath_weight t (path.map includeEdge)
  change (path.map includeEdge).weight N.length =
    ((vertexHeight t (treeRoot t) : ℝ) - (vertexHeight t v : ℝ)) / 2 at hp
  change path.weight N.length = _
  simpa only [DirectedPath.weight_map, vertexHeight_root] using hp

theorem treeLCA_leaf_height (t : HeightTree α) (ht : t.WellFormed)
    (x y : {x // x ∈ t.leaves}) :
    vertexHeight t (treeLCA t (leafVertex t x) (leafVertex t y)) =
      t.pairDistance x.val y.val := by
  revert ht x y
  induction t with
  | leaf a => intro ht x y; rfl
  | fork h l r ihl ihr =>
      intro ht x y
      by_cases hx : x.val ∈ l.leaves <;> by_cases hy : y.val ∈ l.leaves
      · simpa [leafVertex, hx, hy, treeLCA, vertexHeight, pairDistance] using
          ihl ht.1 ⟨x.val, hx⟩ ⟨y.val, hy⟩
      · have hxr : x.val ∉ r.leaves := Finset.disjoint_left.mp ht.2.2.2.2 hx
        simp [leafVertex, hx, hy, treeLCA, vertexHeight, pairDistance, hxr]
      · have hyr : y.val ∉ r.leaves := Finset.disjoint_left.mp ht.2.2.2.2 hy
        simp [leafVertex, hx, hy, treeLCA, vertexHeight, pairDistance, hyr]
      · have hxr : x.val ∈ r.leaves := (Finset.mem_union.mp x.property).resolve_left hx
        have hyr : y.val ∈ r.leaves := (Finset.mem_union.mp y.property).resolve_left hy
        simpa [leafVertex, hx, hy, treeLCA, vertexHeight, pairDistance, hxr, hyr] using
          ihr ht.2.1 ⟨x.val, hxr⟩ ⟨y.val, hyr⟩

/-- Equality of the full source-model distance set, not just membership
of one chosen tree path length. -/
theorem treeDAG_displaysSingleton (t : HeightTree α) (ht : t.WellFormed) :
    (treeDAG t ht).DisplaysSingleton
      (fun x y => (t.pairDistance x.val y.val : ℝ)) := by
  let N := treeDAG t ht
  apply N.displays_singleton_of_upDowns (treeDAG_unique_parent t ht)
  intro x y
  refine ⟨N.lcaUpDown x y, ?_⟩
  rw [N.lcaUpDown_weight, treeDAG_lca, treeDAG_depth]
  change 2 * ((t.rootHeight : ℝ) / 2 -
    ((t.rootHeight : ℝ) - (vertexHeight t (treeLCA t (leafVertex t x) (leafVertex t y)) : ℝ)) / 2) = _
  rw [treeLCA_leaf_height t ht x y]
  ring

/-- Every graph vertex is either one of the labelled leaves or has exactly
two distinct children.  In particular there are no extra unlabelled sinks. -/
theorem treeVertex_binary (t : HeightTree α) (ht : t.WellFormed) (v : TreeVertex t) :
    (∃ x : {x // x ∈ t.leaves}, leafVertex t x = v) ∨
      ∃ a b : TreeVertex t, a ≠ b ∧
        ∀ w, treeEdge t v w ↔ w = a ∨ w = b := by
  revert ht v
  induction t with
  | leaf a =>
      intro ht v
      cases v
      exact Or.inl ⟨⟨a, by simp [leaves]⟩, rfl⟩
  | fork h l r ihl ihr =>
      intro ht v
      rcases v with root | (v | v)
      · cases root
        refine Or.inr ⟨.inr (.inl (treeRoot l)), .inr (.inr (treeRoot r)),
          by simp, ?_⟩
        intro w
        rcases w with ⟨⟩ | (w | w)
        · simp [treeEdge, treeRoot]
        · simp
        · simp
      · rcases ihl ht.1 v with ⟨x, hx⟩ | ⟨a, b, hab, hchildren⟩
        · refine Or.inl ⟨⟨x.val, Finset.mem_union.mpr (Or.inl x.property)⟩, ?_⟩
          simpa [leafVertex, x.property] using
            congrArg (fun z => (Sum.inr (Sum.inl z) : TreeVertex (.fork h l r))) hx
        · refine Or.inr ⟨.inr (.inl a), .inr (.inl b), ?_, ?_⟩
          · intro heq
            exact hab (Sum.inl.inj (Sum.inr.inj heq))
          · intro w
            rcases w with ⟨⟩ | (w | w)
            · simp [treeEdge, treeRoot]
            · simpa using hchildren w
            · simp
      · rcases ihr ht.2.1 v with ⟨x, hx⟩ | ⟨a, b, hab, hchildren⟩
        · have hnot : x.val ∉ l.leaves := by
            intro hxleft
            exact Finset.disjoint_left.mp ht.2.2.2.2 hxleft x.property
          refine Or.inl ⟨⟨x.val, Finset.mem_union.mpr (Or.inr x.property)⟩, ?_⟩
          simpa [leafVertex, hnot] using
            congrArg (fun z => (Sum.inr (Sum.inr z) : TreeVertex (.fork h l r))) hx
        · refine Or.inr ⟨.inr (.inr a), .inr (.inr b), ?_, ?_⟩
          · intro heq
            exact hab (Sum.inr.inj (Sum.inr.inj heq))
          · intro w
            rcases w with ⟨⟩ | (w | w)
            · simp [treeEdge, treeRoot]
            · simp
            · simpa using hchildren w

end HeightTree

/-- A literal positive binary rooted phylogenetic tree inside the original
network model.  Root reachability, no incoming root, terminal labelled leaves
and equidistance are already supplied or proved for `WeightedRootedDAG`; these conditions
add exact binary degrees, one parent for each nonroot, positive arc lengths,
and absence of any unlabelled terminal vertices. -/
structure IsPositiveBinaryTreeDAG {V β : Type*} [Fintype V]
    (N : WeightedRootedDAG V β) : Prop where
  unique_parent : N.UniqueParent
  positive_length : ∀ u v, N.edge u v → 0 < N.length u v
  vertex_cases : ∀ v, (∃ x, N.leaf x = v) ∨
    ∃ a b, a ≠ b ∧ ∀ w, N.edge v w ↔ w = a ∨ w = b

theorem IsPositiveBinaryTreeDAG.terminal_iff {V β : Type*} [Fintype V]
    {N : WeightedRootedDAG V β} (h : IsPositiveBinaryTreeDAG N) (v : V) :
    (∀ w, ¬ N.edge v w) ↔ ∃ x, N.leaf x = v := by
  constructor
  · intro ht
    rcases h.vertex_cases v with hx | ⟨a, b, hab, hc⟩
    · exact hx
    · exact (ht a ((hc a).mpr (Or.inl rfl))).elim
  · rintro ⟨x, rfl⟩
    exact N.leaf_terminal x

/-- Every child has one parent, so every nonleaf has a tree child. -/
theorem IsPositiveBinaryTreeDAG.tree_child {V β : Type*} [Fintype V]
    {N : WeightedRootedDAG V β} (h : IsPositiveBinaryTreeDAG N)
    (v : V) (hv : ∃ w, N.edge v w) :
    ∃ w, N.edge v w ∧ ∀ u, N.edge u w → u = v := by
  obtain ⟨w, hw⟩ := hv
  exact ⟨w, hw, fun u hu => h.unique_parent u v w hu hw⟩

/-- The original source's root-outdegree-two convention follows explicitly
whenever there are at least two distinct labels. -/
theorem IsPositiveBinaryTreeDAG.root_binary_of_distinct_labels
    {V β : Type*} [Fintype V] {N : WeightedRootedDAG V β}
    (h : IsPositiveBinaryTreeDAG N) {x y : β} (hxy : x ≠ y) :
    ∃ a b : V, a ≠ b ∧ ∀ w, N.edge N.root w ↔ w = a ∨ w = b := by
  rcases h.vertex_cases N.root with ⟨z, hz⟩ | hb
  · exact (N.root_ne_leaf_of_distinct_labels hxy z hz.symm).elim
  · exact hb

theorem HeightTree.treeDAG_isPositiveBinary {α : Type*} [DecidableEq α]
    (t : HeightTree α) (ht : t.WellFormed) :
    IsPositiveBinaryTreeDAG (HeightTree.treeDAG t ht) where
  unique_parent := HeightTree.treeDAG_unique_parent t ht
  positive_length := HeightTree.treeLength_pos t ht
  vertex_cases := HeightTree.treeVertex_binary t ht

end BinaryUltrametricDeletion
