import Mathlib

/-!
Concrete finite directed networks and the singleton-distance obstruction.
A topological numbering presents acyclicity. Paths are actual directed
paths; an up-down path has simple branches meeting only at its peak.
No ultrametric inequality or displayed-tree conclusion is a model field.

Source-reviewed proof draft. No Lean compilation has been performed.
-/
noncomputable section
open scoped BigOperators

namespace BinaryUltrametricDeletion

inductive DirectedPath {V : Type*} (E : V → V → Prop) (a : V) : V → Type _
  | nil : DirectedPath E a a
  | snoc {b c : V} : DirectedPath E a b → E b c → DirectedPath E a c

namespace DirectedPath

variable {V : Type*} {E F : V → V → Prop} {a b c : V}

def vertices : {b : V} → DirectedPath E a b → List V
  | _, .nil => [a]
  | c, .snoc p _ => p.vertices.concat c

def weight (l : V → V → ℝ) : {b : V} → DirectedPath E a b → ℝ
  | _, .nil => 0
  | c, @snoc _ _ _ b _ p _ => p.weight l + l b c

def comp (p : DirectedPath E a b) : {c : V} → DirectedPath E b c → DirectedPath E a c
  | _, .nil => p
  | _, .snoc q e => .snoc (p.comp q) e

def map (h : ∀ u v, E u v → F u v) : {b : V} → DirectedPath E a b → DirectedPath F a b
  | _, .nil => .nil
  | _, .snoc p e => .snoc (p.map h) (h _ _ e)

theorem start_mem_vertices (p : DirectedPath E a b) : a ∈ p.vertices := by
  induction p with
  | nil => simp [vertices]
  | snoc p e ih => simp [vertices, ih]

theorem end_mem_vertices (p : DirectedPath E a b) : b ∈ p.vertices := by
  cases p with
  | nil => simp [vertices]
  | snoc p e => simp [vertices]

@[simp] theorem weight_comp (l : V → V → ℝ) (p : DirectedPath E a b)
    (q : DirectedPath E b c) : (p.comp q).weight l = p.weight l + q.weight l := by
  induction q with
  | nil => simp [comp, weight]
  | snoc q e ih => simp [comp, weight, ih, add_assoc]

@[simp] theorem vertices_map (h : ∀ u v, E u v → F u v) (p : DirectedPath E a b) :
    (p.map h).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | snoc p e ih => simp [map, vertices, ih]

@[simp] theorem weight_map (h : ∀ u v, E u v → F u v)
    (l : V → V → ℝ) (p : DirectedPath E a b) :
    (p.map h).weight l = p.weight l := by
  induction p with
  | nil => rfl
  | snoc p e ih => simp [map, weight, ih]

theorem rank_le (rank : V → ℕ) (h : ∀ u v, E u v → rank u < rank v)
    (p : DirectedPath E a b) : rank a ≤ rank b := by
  induction p with
  | nil => exact le_rfl
  | snoc p e ih => exact le_trans ih (h _ _ e).le

theorem rank_lt_of_ne (rank : V → ℕ) (h : ∀ u v, E u v → rank u < rank v)
    (p : DirectedPath E a b) (hne : a ≠ b) : rank a < rank b := by
  cases p with
  | nil => exact (hne rfl).elim
  | snoc p e => exact lt_of_le_of_lt (p.rank_le rank h) (h _ _ e)

theorem rank_mem_le (rank : V → ℕ) (h : ∀ u v, E u v → rank u < rank v)
    (p : DirectedPath E a b) {v : V} (hv : v ∈ p.vertices) : rank v ≤ rank b := by
  induction p with
  | nil =>
    have hv' : v = a := by simpa [vertices] using hv
    subst v
    exact le_rfl
  | @snoc b c p e ih =>
    simp only [vertices, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact le_trans (ih hv) (h _ _ e).le
    · exact le_rfl

theorem rank_start_lt_of_mem_ne (rank : V → ℕ)
    (h : ∀ u v, E u v → rank u < rank v) (p : DirectedPath E a b)
    {v : V} (hv : v ∈ p.vertices) (hne : a ≠ v) : rank a < rank v := by
  induction p with
  | nil => simp [vertices] at hv; exact (hne hv.symm).elim
  | @snoc b c p e ih =>
    simp only [vertices, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact ih hv
    · exact lt_of_le_of_lt (p.rank_le rank h) (h _ _ e)

theorem nodup (rank : V → ℕ) (h : ∀ u v, E u v → rank u < rank v)
    (p : DirectedPath E a b) : p.vertices.Nodup := by
  induction p with
  | nil => simp [vertices]
  | @snoc b c p e ih =>
    rw [vertices, List.nodup_concat]
    refine ⟨?_, ih⟩
    intro hc
    exact (not_le_of_gt (h _ _ e)) (p.rank_mem_le rank h hc)

theorem weight_nonneg (l : V → V → ℝ) (h : ∀ u v, E u v → 0 ≤ l u v)
    (p : DirectedPath E a b) : 0 ≤ p.weight l := by
  induction p with
  | nil => simp [weight]
  | snoc p e ih => exact add_nonneg ih (h _ _ e)

theorem weight_eq_zero_of_endpoints_eq (rank : V → ℕ)
    (h : ∀ u v, E u v → rank u < rank v) (l : V → V → ℝ)
    (p : DirectedPath E a b) (hab : a = b) : p.weight l = 0 := by
  subst b
  cases p with
  | nil => rfl
  | snoc p e =>
    exact ((not_lt_of_ge (p.rank_le rank h)) (h _ _ e)).elim

theorem end_eq_start_of_terminal (p : DirectedPath E a b)
    (ha : ∀ v, ¬ E a v) : b = a := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    exact (ha _ (by simpa only [ih] using e)).elim

end DirectedPath

/-- A finite rooted DAG with labelled leaves and the source's equidistant
root-to-leaf path condition. The binary/tree-child conditions are not needed
for the obstruction, so the theorem is proved for this larger class. -/
structure WeightedRootedDAG (V α : Type*) [Fintype V] where
  edge : V → V → Prop
  root : V
  rank : V → ℕ
  rank_strict : ∀ u v, edge u v → rank u < rank v
  root_no_parent : ∀ v, ¬ edge v root
  parent_exists : ∀ v, v ≠ root → ∃ u, edge u v
  length : V → V → ℝ
  length_nonneg : ∀ u v, edge u v → 0 ≤ length u v
  leaf : α → V
  leaf_injective : Function.Injective leaf
  leaf_terminal : ∀ x v, ¬ edge (leaf x) v
  height : ℝ
  equidistant : ∀ x (p : DirectedPath edge root (leaf x)), p.weight length = height

namespace WeightedRootedDAG

variable {V α : Type*} [Fintype V] (N : WeightedRootedDAG V α)

structure UpDown (x y : α) where
  peak : V
  left : DirectedPath N.edge peak (N.leaf x)
  right : DirectedPath N.edge peak (N.leaf y)
  left_simple : left.vertices.Nodup
  right_simple : right.vertices.Nodup
  intersection : ∀ v, v ∈ left.vertices → v ∈ right.vertices → v = peak

def UpDown.weight {x y : α} (p : N.UpDown x y) : ℝ :=
  p.left.weight N.length + p.right.weight N.length

def distanceSet (x y : α) : Set ℝ := {r | ∃ p : N.UpDown x y, p.weight = r}

def DisplaysSingleton (d : α → α → ℝ) : Prop :=
  ∀ x y, N.distanceSet x y = {d x y}

/-- The harmless diagonal extension of the source's distinct-pair
distance sets is forced by simple up-down paths. -/
theorem distanceSet_self (x : α) : N.distanceSet x x = {0} := by
  ext r
  constructor
  · rintro ⟨p, hp⟩
    have hpeak : p.peak = N.leaf x :=
      (p.intersection _ p.left.end_mem_vertices p.right.end_mem_vertices).symm
    have hl := p.left.weight_eq_zero_of_endpoints_eq N.rank N.rank_strict N.length hpeak
    have hr := p.right.weight_eq_zero_of_endpoints_eq N.rank N.rank_strict N.length hpeak
    apply Set.mem_singleton_iff.mpr
    rw [← hp, UpDown.weight, hl, hr, add_zero]
  · intro hr
    have hr' : r = 0 := Set.mem_singleton_iff.mp hr
    let p : N.UpDown x x :=
      { peak := N.leaf x
        left := .nil
        right := .nil
        left_simple := by simp [DirectedPath.vertices]
        right_simple := by simp [DirectedPath.vertices]
        intersection := by
          intro v hv _
          simpa [DirectedPath.vertices] using hv }
    refine ⟨p, ?_⟩
    simpa [p, UpDown.weight, DirectedPath.weight] using hr'.symm

theorem displaysSingleton_of_offDiagonal {d : α → α → ℝ}
    (hdiag : ∀ x, d x x = 0)
    (hoff : ∀ x y, x ≠ y → N.distanceSet x y = {d x y}) :
    N.DisplaysSingleton d := by
  intro x y
  by_cases hxy : x = y
  · subst y
    rw [N.distanceSet_self, hdiag]
  · exact hoff x y hxy

/-- One incoming arc is selected for every nonroot vertex. -/
def parent (v : V) : V := by
  classical
  exact if h : v = N.root then N.root else Classical.choose (N.parent_exists v h)

@[simp] theorem parent_root : N.parent N.root = N.root := by
  classical
  simp [parent]

theorem parent_edge {v : V} (hv : v ≠ N.root) : N.edge (N.parent v) v := by
  classical
  simpa [parent, hv] using Classical.choose_spec (N.parent_exists v hv)

def selectedEdge (u v : V) : Prop := v ≠ N.root ∧ u = N.parent v

theorem selectedEdge_edge {u v : V} (h : N.selectedEdge u v) : N.edge u v := by
  rw [h.2]
  exact N.parent_edge h.1

theorem selected_rank_strict (u v : V) (h : N.selectedEdge u v) :
    N.rank u < N.rank v := N.rank_strict u v (N.selectedEdge_edge h)

def Ancestor (u v : V) : Prop := ∃ k : ℕ, (N.parent^[k]) v = u

theorem ancestor_refl (v : V) : N.Ancestor v v := ⟨0, rfl⟩

theorem ancestor_trans {u v w : V} (huv : N.Ancestor u v) (hvw : N.Ancestor v w) :
    N.Ancestor u w := by
  obtain ⟨k, hk⟩ := huv
  obtain ⟨l, hl⟩ := hvw
  refine ⟨k+l, ?_⟩
  rw [Function.iterate_add_apply, hl, hk]

@[simp] theorem parent_iterate_root (k : ℕ) : (N.parent^[k]) N.root = N.root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, N.parent_root, ih]

theorem root_ancestor (v : V) : N.Ancestor N.root v := by
  have main : ∀ k : ℕ, ∀ v : V, N.rank v < k → N.Ancestor N.root v := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      by_cases hr : v = N.root
      · subst v; exact N.ancestor_refl _
      · have hp := N.rank_strict _ _ (N.parent_edge hr)
        obtain ⟨j, hj⟩ := ih (N.parent v) (by omega)
        refine ⟨j+1, ?_⟩
        simpa only [Function.iterate_succ_apply] using hj
  exact main (N.rank v+1) v (by omega)

theorem exists_selected_path {u v : V} (h : N.Ancestor u v) :
    Nonempty (DirectedPath N.selectedEdge u v) := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing u v with
  | zero =>
    have hvu : v = u := hk
    subst v
    exact ⟨.nil⟩
  | succ k ih =>
    by_cases hr : v = N.root
    · subst v
      have hu : N.root = u := (N.parent_iterate_root (k+1)).symm.trans hk
      subst u
      exact ⟨.nil⟩
    · have hp : (N.parent^[k]) (N.parent v) = u := by
        simpa only [Function.iterate_succ_apply] using hk
      obtain ⟨p⟩ := ih (u := u) (v := N.parent v) hp
      exact ⟨p.snoc ⟨hr, rfl⟩⟩

/-- The selected arcs are an actual rooted arborescence. -/
theorem selected_path_unique {v : V}
    (p q : DirectedPath N.selectedEdge N.root v) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | snoc q e => exact (e.1 rfl).elim
  | @snoc b c p e ih =>
    cases q with
    | nil => exact (e.1 rfl).elim
    | @snoc d _ q f =>
      have hbd : b = d := e.2.trans f.2.symm
      subst d
      have hpq : p = q := ih q
      subst q
      rfl

theorem ancestor_comparable {u v w : V}
    (hu : N.Ancestor u w) (hv : N.Ancestor v w) :
    N.Ancestor u v ∨ N.Ancestor v u := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨l, hl⟩ := hv
  rcases le_total k l with hkl | hlk
  · right
    refine ⟨l-k, ?_⟩
    rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkl]
    exact hl
  · left
    refine ⟨k-l, ?_⟩
    rw [← hl, ← Function.iterate_add_apply, Nat.sub_add_cancel hlk]
    exact hk

theorem ancestor_rank_le {u v : V} (h : N.Ancestor u v) : N.rank u ≤ N.rank v := by
  obtain ⟨p⟩ := N.exists_selected_path h
  exact p.rank_le N.rank N.selected_rank_strict

theorem ancestor_eq_of_rank_le {u v : V} (h : N.Ancestor u v)
    (hvu : N.rank v ≤ N.rank u) : u = v := by
  by_contra hne
  obtain ⟨p⟩ := N.exists_selected_path h
  exact (not_lt_of_ge hvu) (p.rank_lt_of_ne N.rank N.selected_rank_strict hne)

theorem ancestor_antisymm {u v : V} (huv : N.Ancestor u v) (hvu : N.Ancestor v u) :
    u = v := N.ancestor_eq_of_rank_le huv (N.ancestor_rank_le hvu)

theorem ancestor_parent_of_ne {u v : V} (h : N.Ancestor u v) (hne : u ≠ v) :
    N.Ancestor u (N.parent v) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact (hne hk.symm).elim
  | succ k =>
    exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩

theorem selected_edge_ancestor {u v : V} (h : N.selectedEdge u v) : N.Ancestor u v := by
  refine ⟨1, ?_⟩
  simpa only [Function.iterate_one] using h.2.symm

theorem selected_path_mem_ancestor {u v r : V} (p : DirectedPath N.selectedEdge u v)
    (hr : r ∈ p.vertices) : N.Ancestor r v := by
  induction p with
  | nil =>
    have hru : r = u := by simpa [DirectedPath.vertices] using hr
    subst r
    exact N.ancestor_refl _
  | @snoc b c p e ih =>
    simp only [DirectedPath.vertices, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact N.ancestor_trans (ih hr) (N.selected_edge_ancestor e)
    · exact N.ancestor_refl _

theorem selected_path_ancestor {u v : V} (p : DirectedPath N.selectedEdge u v) :
    N.Ancestor u v := N.selected_path_mem_ancestor p p.start_mem_vertices

theorem selected_path_mem_of_between {u v r : V}
    (p : DirectedPath N.selectedEdge u v) (hur : N.Ancestor u r)
    (hrv : N.Ancestor r v) : r ∈ p.vertices := by
  induction p with
  | nil =>
    have hru : r = u := N.ancestor_antisymm hrv hur
    simp [DirectedPath.vertices, hru]
  | @snoc b c p e ih =>
    by_cases hrc : r = c
    · simp [DirectedPath.vertices, hrc]
    · have hrb : N.Ancestor r b := by
        rw [e.2]
        exact N.ancestor_parent_of_ne hrv hrc
      have hr := ih hrb
      simp [DirectedPath.vertices, hr]

theorem exists_lca (x y : V) :
    ∃ u : V, N.Ancestor u x ∧ N.Ancestor u y ∧
      ∀ v : V, N.Ancestor v x → N.Ancestor v y → N.rank v ≤ N.rank u := by
  classical
  let S : Finset V := Finset.univ.filter (fun u => N.Ancestor u x ∧ N.Ancestor u y)
  have hS : S.Nonempty := ⟨N.root, by simp [S, N.root_ancestor]⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image S N.rank hS
  have hau : N.Ancestor u x ∧ N.Ancestor u y := by simpa [S] using hu
  exact ⟨u, hau.1, hau.2, fun v hx hy => hmax v (by simp [S, hx, hy])⟩

def lca (x y : V) : V := Classical.choose (N.exists_lca x y)

theorem lca_spec (x y : V) :
    N.Ancestor (N.lca x y) x ∧ N.Ancestor (N.lca x y) y ∧
      ∀ v : V, N.Ancestor v x → N.Ancestor v y → N.rank v ≤ N.rank (N.lca x y) :=
  Classical.choose_spec (N.exists_lca x y)

theorem ancestor_lca {u x y : V} (hx : N.Ancestor u x) (hy : N.Ancestor u y) :
    N.Ancestor u (N.lca x y) := by
  have hs := N.lca_spec x y
  rcases N.ancestor_comparable hx hs.1 with h | h
  · exact h
  · have he : N.lca x y = u := N.ancestor_eq_of_rank_le h (hs.2.2 u hx hy)
    rw [he]
    exact N.ancestor_refl _

def rootPath (v : V) : DirectedPath N.selectedEdge N.root v :=
  Classical.choice (N.exists_selected_path (N.root_ancestor v))

/-- With two distinct labels the root cannot itself be a labelled leaf:
terminality would force both actual root-to-leaf paths to be trivial. -/
theorem root_ne_leaf_of_distinct_labels {x y : α} (hxy : x ≠ y) (z : α) :
    N.root ≠ N.leaf z := by
  intro hz
  have ht : ∀ v, ¬ N.edge N.root v := by
    simpa only [hz] using N.leaf_terminal z
  have hx : N.leaf x = N.root :=
    ((N.rootPath (N.leaf x)).map
      (fun a b e => N.selectedEdge_edge e)).end_eq_start_of_terminal ht
  have hy : N.leaf y = N.root :=
    ((N.rootPath (N.leaf y)).map
      (fun a b e => N.selectedEdge_edge e)).end_eq_start_of_terminal ht
  exact hxy (N.leaf_injective (hx.trans hy.symm))

def depth (v : V) : ℝ := (N.rootPath v).weight N.length

theorem depth_add_path {u v : V} (p : DirectedPath N.selectedEdge u v) :
    N.depth u + p.weight N.length = N.depth v := by
  have hp : (N.rootPath u).comp p = N.rootPath v := N.selected_path_unique _ _
  simpa only [DirectedPath.weight_comp, depth] using
    congrArg (fun q => q.weight N.length) hp

theorem depth_mono {u v : V} (h : N.Ancestor u v) : N.depth u ≤ N.depth v := by
  obtain ⟨p⟩ := N.exists_selected_path h
  have hp := p.weight_nonneg N.length (fun a b e => N.length_nonneg a b (N.selectedEdge_edge e))
  linarith [N.depth_add_path p]

theorem depth_leaf (x : α) : N.depth (N.leaf x) = N.height := by
  have h := N.equidistant x ((N.rootPath (N.leaf x)).map
    (fun a b e => N.selectedEdge_edge e))
  simpa only [DirectedPath.weight_map, depth] using h

def lcaUpDown (x y : α) : N.UpDown x y := by
  let u := N.lca (N.leaf x) (N.leaf y)
  let p := Classical.choice (N.exists_selected_path (N.lca_spec (N.leaf x) (N.leaf y)).1)
  let q := Classical.choice (N.exists_selected_path (N.lca_spec (N.leaf x) (N.leaf y)).2.1)
  refine ⟨u, p.map (fun a b e => N.selectedEdge_edge e),
    q.map (fun a b e => N.selectedEdge_edge e), ?_, ?_, ?_⟩
  · simpa only [DirectedPath.vertices_map] using p.nodup N.rank N.selected_rank_strict
  · simpa only [DirectedPath.vertices_map] using q.nodup N.rank N.selected_rank_strict
  · intro v hp hq
    simp only [DirectedPath.vertices_map] at hp hq
    have hmax := (N.lca_spec (N.leaf x) (N.leaf y)).2.2 v
      (N.selected_path_mem_ancestor p hp) (N.selected_path_mem_ancestor q hq)
    by_contra hne
    have hlt := p.rank_start_lt_of_mem_ne N.rank N.selected_rank_strict hp (Ne.symm hne)
    exact (not_lt_of_ge hmax) hlt

theorem lcaUpDown_weight (x y : α) :
    (N.lcaUpDown x y).weight = 2 * (N.height - N.depth (N.lca (N.leaf x) (N.leaf y))) := by
  let p := Classical.choice (N.exists_selected_path (N.lca_spec (N.leaf x) (N.leaf y)).1)
  let q := Classical.choice (N.exists_selected_path (N.lca_spec (N.leaf x) (N.leaf y)).2.1)
  have hp := N.depth_add_path p
  have hq := N.depth_add_path q
  rw [N.depth_leaf] at hp hq
  change (p.map (fun a b e => N.selectedEdge_edge e)).weight N.length +
    (q.map (fun a b e => N.selectedEdge_edge e)).weight N.length = _
  simp only [DirectedPath.weight_map]
  linarith

theorem singleton_distance_formula {d : α → α → ℝ} (hd : N.DisplaysSingleton d)
    (x y : α) : d x y = 2 * (N.height - N.depth (N.lca (N.leaf x) (N.leaf y))) := by
  have hm : (N.lcaUpDown x y).weight ∈ N.distanceSet x y := ⟨N.lcaUpDown x y, rfl⟩
  rw [hd x y] at hm
  have he : (N.lcaUpDown x y).weight = d x y := Set.mem_singleton_iff.mp hm
  exact he.symm.trans (N.lcaUpDown_weight x y)

/-- Singleton simple up-down distance sets in an equidistant finite rooted
DAG necessarily satisfy the strong triangle inequality. -/
theorem singleton_impliesUltra {d : α → α → ℝ} (hd : N.DisplaysSingleton d)
    (x y z : α) : d x z ≤ max (d x y) (d y z) := by
  have hxy := N.lca_spec (N.leaf x) (N.leaf y)
  have hyz := N.lca_spec (N.leaf y) (N.leaf z)
  rcases N.ancestor_comparable hxy.2.1 hyz.1 with hab | hba
  · have haz := N.ancestor_trans hab hyz.2.1
    have hac := N.ancestor_lca hxy.1 haz
    have hh := N.depth_mono hac
    have hdistance : d x z ≤ d x y := by
      rw [N.singleton_distance_formula hd x z, N.singleton_distance_formula hd x y]
      linarith
    exact le_trans hdistance (le_max_left _ _)
  · have hbx := N.ancestor_trans hba hxy.1
    have hbc := N.ancestor_lca hbx hyz.2.1
    have hh := N.depth_mono hbc
    have hdistance : d x z ≤ d y z := by
      rw [N.singleton_distance_formula hd x z, N.singleton_distance_formula hd y z]
      linarith
    exact le_trans hdistance (le_max_right _ _)

/-! The converse representation helper for actual rooted trees. Its input
is graph-theoretic unique parentage, not a condition on distances. -/

def UniqueParent : Prop :=
  ∀ a b v : V, N.edge a v → N.edge b v → a = b

theorem edge_selected_of_unique_parent (hu : N.UniqueParent) {u v : V}
    (he : N.edge u v) : N.selectedEdge u v := by
  have hv : v ≠ N.root := by
    intro h
    subst v
    exact N.root_no_parent u he
  exact ⟨hv, hu u (N.parent v) v he (N.parent_edge hv)⟩

theorem upDown_peak_eq_lca_of_unique_parent (hu : N.UniqueParent)
    {x y : α} (p : N.UpDown x y) : p.peak = N.lca (N.leaf x) (N.leaf y) := by
  let left := p.left.map (fun a b e => N.edge_selected_of_unique_parent hu e)
  let right := p.right.map (fun a b e => N.edge_selected_of_unique_parent hu e)
  have hx := N.selected_path_ancestor left
  have hy := N.selected_path_ancestor right
  have hpl := N.ancestor_lca hx hy
  have hleft := N.selected_path_mem_of_between left hpl
    (N.lca_spec (N.leaf x) (N.leaf y)).1
  have hright := N.selected_path_mem_of_between right hpl
    (N.lca_spec (N.leaf x) (N.leaf y)).2.1
  have hl : N.lca (N.leaf x) (N.leaf y) ∈ p.left.vertices := by
    simpa only [left, DirectedPath.vertices_map] using hleft
  have hr : N.lca (N.leaf x) (N.leaf y) ∈ p.right.vertices := by
    simpa only [right, DirectedPath.vertices_map] using hright
  exact (p.intersection _ hl hr).symm

theorem upDown_weight_formula_of_unique_parent (hu : N.UniqueParent)
    {x y : α} (p : N.UpDown x y) :
    p.weight = 2 * (N.height - N.depth (N.lca (N.leaf x) (N.leaf y))) := by
  let left := p.left.map (fun a b e => N.edge_selected_of_unique_parent hu e)
  let right := p.right.map (fun a b e => N.edge_selected_of_unique_parent hu e)
  have hl := N.depth_add_path left
  have hr := N.depth_add_path right
  simp only [left, right, DirectedPath.weight_map, N.depth_leaf] at hl hr
  have hp := N.upDown_peak_eq_lca_of_unique_parent hu p
  unfold UpDown.weight
  rw [← hp]
  linarith

theorem upDown_weight_eq_of_unique_parent (hu : N.UniqueParent)
    {x y : α} (p q : N.UpDown x y) : p.weight = q.weight := by
  rw [N.upDown_weight_formula_of_unique_parent hu p,
    N.upDown_weight_formula_of_unique_parent hu q]

/-- To prove exact singleton display for a genuine rooted tree, it is
enough to exhibit an actual simple up-down path of each prescribed weight. -/
theorem displays_singleton_of_upDowns (hu : N.UniqueParent) (d : α → α → ℝ)
    (hw : ∀ x y, ∃ p : N.UpDown x y, p.weight = d x y) : N.DisplaysSingleton d := by
  intro x y
  obtain ⟨q, hq⟩ := hw x y
  ext r
  constructor
  · rintro ⟨p, hp⟩
    exact Set.mem_singleton_iff.mpr
      (hp.symm.trans ((N.upDown_weight_eq_of_unique_parent hu p q).trans hq))
  · intro hr
    have hr' : r = d x y := Set.mem_singleton_iff.mp hr
    exact ⟨q, hq.trans hr'.symm⟩

end WeightedRootedDAG

end BinaryUltrametricDeletion
