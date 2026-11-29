import BlockGlue
import PathColors

/-! Bounded palettes for leaf induced path partitions. Inspect a tree
decomposition in parent-before-child order. Each parent separates its
new child bag from earlier bags, as expressed by the two sides of the
parent-child cut. Every connected path meeting both sides must meet the
parent. This allows quotient-bag colors to be assigned consistently. -/
namespace Palette

variable {V C : Type}

def DistinctOn (s : List V) (f : V → C) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → f x = f y → x = y

/-- A bound on bag length supplies an injective assignment to palette slots. -/
theorem local_slots (s : List V) {q : Nat} (pos : 0 < q) (width : s.length ≤ q) :
    ∃ f : V → Fin q, DistinctOn s f := by
  classical
  let f (x : V) : Fin q :=
    if h : x ∈ s then (Classical.choose (List.get_of_mem h)).castLE width else ⟨0, pos⟩
  refine ⟨f, ?_⟩
  intro x y hx hy e
  have val := congrArg Fin.val e
  simp only [f, dif_pos hx, dif_pos hy, Fin.coe_castLE] at val
  have eqIndex := Fin.ext val
  exact (Classical.choose_spec (List.get_of_mem hx)).symm.trans
    ((congrArg s.get eqIndex).trans (Classical.choose_spec (List.get_of_mem hy)))

private def swap [DecidableEq C] (a b x : C) : C :=
  if x = a then b else if x = b then a else x

private theorem swap_twice [DecidableEq C] (a b x : C) :
    swap a b (swap a b x) = x := by
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [swap]

/-- Relabel local palette slots so that their labels match the previous
assignment on a separator, preserving injectivity throughout the bag. -/
theorem align [DecidableEq C] (s shared : List V) (f old : V → C)
    (hf : DistinctOn s f) (ho : DistinctOn shared old)
    (inside : ∀ x, x ∈ shared → x ∈ s) :
    ∃ g : V → C, DistinctOn s g ∧ ∀ x, x ∈ shared → g x = old x := by
  classical
  induction shared with
  | nil => exact ⟨f, hf, by simp⟩
  | cons head tail ih =>
    have sub {x} (h : x ∈ tail) : x ∈ head :: tail := List.mem_cons.mpr (.inr h)
    have headIn : head ∈ head :: tail := List.mem_cons.mpr (.inl rfl)
    obtain ⟨g, hg, agree⟩ := ih (fun _ _ hx hy e => ho (sub hx) (sub hy) e)
      (fun x hx => inside x (sub hx))
    by_cases already : head ∈ tail
    · refine ⟨g, hg, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact agree _ already
      · exact agree _ h
    let new := fun x => swap (g head) (old head) (g x)
    refine ⟨new, ?_, ?_⟩
    · intro x y hx hy e
      apply hg hx hy
      have e' := congrArg (swap (g head) (old head)) e
      simpa [new, swap_twice] using e'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · simp [new, swap]
      · have ne : x ≠ head := fun e => already (e ▸ h)
        have neG : g x ≠ g head := fun e =>
          ne (hg (inside x (sub h)) (inside head headIn) e)
        have neOld : g x ≠ old head := fun e =>
          ne (ho (sub h) headIn ((agree x h).symm.trans e))
        simpa [new, swap, neG, neOld] using agree x h

/-- After removing the parent bag, the two open sides have no crossing
arc. The Boolean label can be arbitrary on the parent itself. -/
structure Cut (arc : V → V → Prop) (bag parent : List V) (past : List (List V)) where
  side : V → Bool
  childSide : ∀ v, v ∈ bag → v ∉ parent → side v = true
  pastSide : ∀ v, v ∈ past.flatten → v ∉ parent → side v = false
  edgeSide : ∀ ⦃u v⦄, arc u v → u ∉ parent → v ∉ parent → side u = side v

/-- The order of bags is stored newest first, so the induction adds a
new bag to a parent-before-child traversal. -/
inductive CutOrder (arc : V → V → Prop) : List (List V) → Prop where
  | empty : CutOrder arc []
  | first (bag) : CutOrder arc [bag]
  | next {past} (prior : CutOrder arc past) (bag parent : List V)
      (parentIn : parent ∈ past) (split : Cut arc bag parent past) :
      CutOrder arc (bag :: past)

private theorem side_constant {arc : V → V → Prop} {last : V → V} {t : V}
    {bag parent past} (cut : Cut arc bag parent past)
    (avoids : ∀ x, last x = t → x ∉ parent) {x y}
    (walk : PathColors.Reach (PathColors.Mono arc last) x y)
    (hx : last x = t) : cut.side x = cut.side y := by
  induction walk with
  | nil => rfl
  | cons e _ ih =>
    have hv := e.2.symm.trans hx
    exact (cut.edgeSide e.1 (avoids _ hx) (avoids _ hv)).trans (ih hv)

/-- A path represented in both the new bag and the past is represented
in the parent, even when its two representatives are different vertices. -/
theorem shared_path_in_parent {arc : V → V → Prop} (p : PathColors.LeafPathPartition arc)
    {bag parent past} (cut : Cut arc bag parent past) {t}
    (child : t ∈ bag.map p.last) (earlier : ∃ b ∈ past, t ∈ b.map p.last) :
    t ∈ parent.map p.last := by
  classical
  apply Classical.byContradiction
  intro miss
  have avoids : ∀ x, p.last x = t → x ∉ parent := fun x hx h =>
    miss (List.mem_map.mpr ⟨x, h, hx⟩)
  obtain ⟨u, hub, hu⟩ := List.mem_map.mp child
  obtain ⟨b, hb, ht⟩ := earlier
  obtain ⟨v, hvb, hv⟩ := List.mem_map.mp ht
  have right := cut.childSide u hub (avoids u hu)
  have left := cut.pastSide v (List.mem_flatten.mpr ⟨b, hb, hvb⟩) (avoids v hv)
  have xu := side_constant cut avoids (p.reaches u) hu
  have xv := side_constant cut avoids (p.reaches v) hv
  rw [hu, right] at xu
  rw [hv, left] at xv
  exact Bool.noConfusion (xu.trans xv.symm)

/-- The quotient obtained by identifying each path with its sink admits
a coloring injective on each quotient bag, using q colors. -/
theorem color_bags {arc : V → V → Prop} (p : PathColors.LeafPathPartition arc)
    {bags : List (List V)} (tree : CutOrder arc bags) {q : Nat} (pos : 0 < q)
    (bound : ∀ b ∈ bags, b.length ≤ q) :
    ∃ f : V → Fin q, ∀ b ∈ bags, DistinctOn (b.map p.last) f := by
  classical
  induction tree with
  | empty => exact ⟨fun _ => ⟨0, pos⟩, by simp⟩
  | first b =>
    have bw : (b.map p.last).length ≤ q := by simpa using bound b (by simp)
    obtain ⟨f, good⟩ := local_slots (b.map p.last) pos bw
    exact ⟨f, fun z h => by simpa [List.mem_singleton.mp h] using good⟩
  | @next past prior b parent parentIn cut ih =>
    have prev {z} (hz : z ∈ past) : z ∈ b :: past := List.mem_cons.mpr (.inr hz)
    obtain ⟨old, proper⟩ := ih (fun z hz => bound z (prev hz))
    let used := fun t => ∃ z ∈ past, t ∈ z.map p.last
    let s := b.map p.last
    let shared := s.filter (fun t => decide (used t))
    have filterSpec (x : V) : x ∈ shared ↔ x ∈ s ∧ used x := by simp [shared]
    have sep : ∀ x, x ∈ shared → x ∈ parent.map p.last := by
      intro x hx
      obtain ⟨h1, h2⟩ := (filterSpec x).mp hx
      exact shared_path_in_parent p cut h1 h2
    have sz : s.length ≤ q := by simpa [s] using bound b (by simp)
    obtain ⟨f, fresh⟩ := local_slots s pos sz
    obtain ⟨g, hg, agree⟩ := align s shared f old fresh
      (fun x y hx hy he => proper parent parentIn (sep x hx) (sep y hy) he)
      (fun x hx => ((filterSpec x).mp hx).1)
    let color := fun x => if used x then old x else g x
    have curr : ∀ x, x ∈ s → color x = g x := by
      intro x hx
      by_cases h : used x
      · simpa [color, h] using (agree x ((filterSpec x).mpr ⟨hx, h⟩)).symm
      · simp [color, h]
    refine ⟨color, ?_⟩
    intro z hz x y hx hy he
    rcases List.mem_cons.mp hz with rfl | hprev
    · exact hg hx hy ((curr x hx).symm.trans (he.trans (curr y hy)))
    · have ux : used x := ⟨z, hprev, hx⟩
      have uy : used y := ⟨z, hprev, hy⟩
      exact proper z hprev hx hy (by simpa [color, ux, uy] using he)

/-- The palette bound for a width-(q-1) decomposition in cut order.
The index of each DAG vertex is a topological rank. -/
theorem partition_iff_bounded_colors {n q : Nat} {arc : Fin n → Fin n → Prop}
    (order : ∀ ⦃u v⦄, arc u v → u.val < v.val) {bags : List (List (Fin n))}
    (tree : CutOrder arc bags) (pos : 0 < q) (bound : ∀ b ∈ bags, b.length ≤ q)
    (cover : ∀ ⦃u v⦄, arc u v → ∃ b ∈ bags, u ∈ b ∧ v ∈ b) :
    Nonempty (PathColors.LeafPathPartition arc) ↔ ∃ c : Fin n → Fin q, PathColors.Local arc c := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨f, proper⟩ := color_bags p tree pos bound
    have localEnd := PathColors.local_of_partition p
    let color := fun v => f (p.last v)
    have forward : ∀ ⦃u v⦄, PathColors.Mono arc p.last u v → PathColors.Mono arc color u v :=
      by intro u v a; exact ⟨a.1, congrArg f a.2⟩
    have backward : ∀ ⦃u v⦄, PathColors.Mono arc color u v → PathColors.Mono arc p.last u v := by
      intro u v a
      obtain ⟨b, hb, hu, hv⟩ := cover a.1
      exact ⟨a.1, proper b hb (List.mem_map.mpr ⟨_, hu, rfl⟩)
        (List.mem_map.mpr ⟨_, hv, rfl⟩) a.2⟩
    refine ⟨color, ⟨?_, ?_, ?_⟩⟩
    · intro x y z a b
      exact localEnd.pred (backward a) (backward b)
    · intro x y z a b
      exact localEnd.succ (backward a) (backward b)
    · intro u v a
      obtain ⟨w, hw⟩ := localEnd.continues a
      exact ⟨w, forward hw⟩
  · rintro ⟨c, hc⟩
    exact PathColors.partition_of_local order hc

section Traversal

open BlockGlue
variable {I : Type} {G : Graph V} {q : Nat}

private def InPrefix (d : Decomposition G I q) (nodes : List I) (x y : I) : Prop :=
  d.tree.adj x y ∧ x ∈ nodes ∧ y ∈ nodes

private structure Visit (d : Decomposition G I q) (root : I) where
  nodes : List I
  home : root ∈ nodes
  connected : ∀ i ∈ nodes, Walk (InPrefix d nodes) i root
  valid : CutOrder G.edge (nodes.map d.bag)

private theorem constant_walk {R : I → I → Prop} {side : I → Prop}
    (h : ∀ ⦃x y⦄, R x y → (side x ↔ side y)) {i j} (w : Walk R i j) :
    side i ↔ side j := by
  induction w with
  | nil => rfl
  | cons edge _ ih => exact (h edge).trans ih

/-- The bridge between a parent and a fresh child induces the cut on DAG
vertices used in CutOrder. Running intersection prevents any vertex
outside the parent bag from occurring on both sides of this bridge. -/
private noncomputable def bridgeCut {d : Decomposition G I q} {root : I}
    (v : Visit d root) {child parent : I} (edge : d.tree.adj child parent)
    (fresh : child ∉ v.nodes) (old : parent ∈ v.nodes) :
    Cut G.edge (d.bag child) (d.bag parent) (v.nodes.map d.bag) := by
  classical
  let side := Classical.choose (d.tree.bridge edge)
  have spec := Classical.choose_spec (d.tree.bridge edge)
  have top : side child := spec.1
  have bot : ¬side parent := spec.2.1
  have diff (x y : I) (adj : d.tree.adj x y) (ne : ¬(x = child ∧ y = parent))
      (nr : ¬(y = child ∧ x = parent)) : side x ↔ side y := by
    constructor
    · intro hx
      exact Classical.byContradiction (fun hy => ne (spec.2.2 adj hx hy))
    · intro hy
      exact Classical.byContradiction (fun hx => nr (spec.2.2 (d.tree.symm adj) hy hx))
  have oldSides : ∀ ⦃i j⦄, InPrefix d v.nodes i j → (side i ↔ side j) := by
    intro i j h
    exact diff _ _ h.1 (fun e => fresh (e.1 ▸ h.2.1)) (fun e => fresh (e.1 ▸ h.2.2))
  have oldDown (i : I) (hi : i ∈ v.nodes) : ¬side i := by
    intro h
    exact bot ((constant_walk oldSides (v.connected parent old)).mpr
      ((constant_walk oldSides (v.connected i hi)).mp h))
  have common {x : V} (hx : x ∉ d.bag parent) {i j : I}
      (hi : x ∈ d.bag i) (hj : x ∈ d.bag j) : side i ↔ side j := by
    apply constant_walk (R := OccStep d.tree.adj d.bag x) _ (d.running hi hj)
    intro a b adj
    exact diff _ _ adj.1 (fun e => hx (e.2 ▸ adj.2.2)) (fun e => hx (e.2 ▸ adj.2.1))
  let onChild := fun x => ∃ i, x ∈ d.bag i ∧ side i
  refine ⟨fun x => decide (onChild x), ?_, ?_, ?_⟩
  · intro x hx _
    exact decide_eq_true ⟨child, hx, top⟩
  · intro x hx hp
    obtain ⟨b, hb, xb⟩ := List.mem_flatten.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact decide_eq_false (fun ⟨j, xj, sj⟩ => oldDown i hi ((common hp xj xb).mp sj))
  · intro x y xy hx hy
    obtain ⟨b, xb, yb⟩ := d.endpoints xy
    apply congrArg (fun p : Prop => decide p)
    apply propext
    constructor
    · rintro ⟨i, xi, si⟩
      exact ⟨b, yb, (common hx xi xb).mp si⟩
    · rintro ⟨i, yi, si⟩
      exact ⟨b, xb, (common hy yi yb).mp si⟩

private noncomputable def visitChild {d : Decomposition G I q} {root : I}
    (v : Visit d root) {x y : I} (xy : d.tree.adj x y) (hx : x ∈ v.nodes)
    (new : y ∉ v.nodes) : Visit d root := by
  let sub {i : I} (hi : i ∈ v.nodes) : i ∈ y :: v.nodes := List.mem_cons.mpr (Or.inr hi)
  have lift (i) (hi : i ∈ v.nodes) : Walk (InPrefix d (y :: v.nodes)) i root :=
    (v.connected i hi).lift id (fun _ _ h => ⟨h.1, sub h.2.1, sub h.2.2⟩)
  refine ⟨y :: v.nodes, sub v.home, ?_, .next v.valid (d.bag y) (d.bag x)
    (List.mem_map.mpr ⟨x, hx, rfl⟩) (bridgeCut v (d.tree.symm xy) new hx)⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | old
  · exact .cons ⟨d.tree.symm xy, List.mem_cons.mpr (Or.inl rfl), sub hx⟩ (lift _ hx)
  · exact lift _ old

private theorem visitWalk {d : Decomposition G I q} {root : I}
    {i j} (w : Walk d.tree.adj i j) (v : Visit d root) (hi : i ∈ v.nodes) :
    ∃ v' : Visit d root, j ∈ v'.nodes ∧ ∀ x ∈ v.nodes, x ∈ v'.nodes := by
  classical
  induction w generalizing v with
  | nil => exact ⟨v, hi, fun _ h => h⟩
  | @cons x y z e _ ih =>
    by_cases old : y ∈ v.nodes
    · exact ih v old
    · let tmp := visitChild v e hi old
      obtain ⟨v', hz, mono⟩ := ih tmp (List.mem_cons.mpr (Or.inl rfl))
      exact ⟨v', hz, fun t ht => mono t (List.mem_cons.mpr (Or.inr ht))⟩

private theorem visitAll {d : Decomposition G I q} {root : I} (targets : List I)
    (v : Visit d root) : ∃ v' : Visit d root,
      (∀ x ∈ targets, x ∈ v'.nodes) ∧ (∀ x ∈ v.nodes, x ∈ v'.nodes) := by
  induction targets generalizing v with
  | nil => exact ⟨v, by simp, fun _ h => h⟩
  | cons i rest ih =>
    obtain ⟨tmp, hi, sub⟩ := visitWalk (d.tree.connected root i) v v.home
    obtain ⟨v', all, next⟩ := ih tmp
    exact ⟨v', fun x hx => by rcases List.mem_cons.mp hx with rfl | hr
                              · exact next _ hi
                              · exact all _ hr, fun x hx => next _ (sub x hx)⟩

/-- Every finite tree decomposition with a root bag admits a traversal
having the cut-order property, with all original bag and arc bounds. -/
theorem of_decomposition (d : Decomposition G I q) (root : I) :
    ∃ bags, CutOrder G.edge bags ∧ (∀ b ∈ bags, b.length ≤ q) ∧
      ∀ ⦃u v⦄, G.edge u v → ∃ b ∈ bags, u ∈ b ∧ v ∈ b := by
  let start : Visit d root := ⟨[root], by simp,
    fun i hi => by rw [List.mem_singleton.mp hi]; exact .nil _, .first _⟩
  obtain ⟨v, all, _⟩ := visitAll d.tree.nodes start
  refine ⟨v.nodes.map d.bag, v.valid, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact d.size i
  · intro u t ut
    obtain ⟨i, hu, ht⟩ := d.endpoints ut
    exact ⟨_, List.mem_map.mpr ⟨i, all i (d.tree.exhaustive i), rfl⟩, hu, ht⟩

/-- An ordinary rooted tree decomposition with bags of size q suffices
for the q-color leaf-path criterion. -/
theorem partition_iff_palette {n : Nat} {A : Graph (Fin n)} (d : Decomposition A I q)
    (root : I) (pos : 0 < q) (order : ∀ ⦃u v⦄, A.edge u v → u.val < v.val) :
    Nonempty (PathColors.LeafPathPartition A.edge) ↔ ∃ c : Fin n → Fin q, PathColors.Local A.edge c := by
  obtain ⟨bags, tree, cap, cover⟩ := of_decomposition d root
  exact partition_iff_bounded_colors order tree pos cap cover

end Traversal

end Palette
