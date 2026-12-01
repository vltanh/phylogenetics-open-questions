import Std

/-! Finite tree decompositions may be glued at one articulation vertex.
The two attachment bags may be chosen anywhere in their respective trees. -/
namespace BlockGlue

universe u
variable {V I J : Type u}

/-- A finite walk, represented by its successive edge proofs. -/
inductive Walk {I : Type u} (adj : I → I → Prop) : I → I → Prop where
  | nil (a) : Walk adj a a
  | cons {a b c} : adj a b → Walk adj b c → Walk adj a c

theorem Walk.append {adj : I → I → Prop} {a b c} (p : Walk adj a b)
    (q : Walk adj b c) : Walk adj a c := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Walk.lift {adj : I → I → Prop} {adj' : J → J → Prop} (f : I → J)
    (h : ∀ a b, adj a b → adj' (f a) (f b)) {a b} (p : Walk adj a b) :
    Walk adj' (f a) (f b) := by
  induction p with
  | nil => exact .nil _
  | cons hp _ ih => exact .cons (h _ _ hp) ih

/-- An explicit finite, connected undirected tree. Each edge is the only
edge crossing some cut in the indicated direction. Thus each edge is a
bridge (a cycle would cross that cut again). -/
structure Tree (I : Type u) where
  anchor : I
  nodes : List I
  exhaustive : ∀ i, i ∈ nodes
  adj : I → I → Prop
  symm : ∀ {i j}, adj i j → adj j i
  connected : ∀ i j, Walk adj i j
  bridge : ∀ {i j}, adj i j → ∃ s : I → Prop, s i ∧ ¬s j ∧
    ∀ ⦃x y⦄, adj x y → s x → ¬s y → x = i ∧ y = j

/-- Put a single edge between two given nodes of disjoint trees. -/
def link (l : Tree I) (r : Tree J) (i : I) (j : J) :
    Sum I J → Sum I J → Prop
  | .inl x, .inl y => l.adj x y
  | .inr x, .inr y => r.adj x y
  | .inl x, .inr y => x = i ∧ y = j
  | .inr x, .inl y => x = j ∧ y = i

theorem link_bridge (l : Tree I) (r : Tree J) (i : I) (j : J)
    {a b} (e : link l r i j a b) : ∃ s : Sum I J → Prop, s a ∧ ¬s b ∧
      ∀ ⦃x y⦄, link l r i j x y → s x → ¬s y → x = a ∧ y = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨s, ha, hb, cut⟩ := l.bridge e
      refine ⟨Sum.elim s (fun _ => s i), ha, hb, ?_⟩
      intro x y h hx hy
      cases x <;> cases y
      · exact ⟨congrArg Sum.inl (cut h hx hy).1, congrArg Sum.inl (cut h hx hy).2⟩
      · rcases h with ⟨rfl, rfl⟩; exact False.elim (hy hx)
      · rcases h with ⟨rfl, rfl⟩; exact False.elim (hy hx)
      · exact False.elim (hy hx)
    | inr b =>
      rcases e with ⟨rfl, rfl⟩
      refine ⟨Sum.elim (fun _ => True) (fun _ => False), trivial, id, ?_⟩
      intro x y h hx hy
      cases x <;> cases y
      · exact False.elim (hy trivial)
      · exact ⟨congrArg Sum.inl h.1, congrArg Sum.inr h.2⟩
      · exact False.elim hx
      · exact False.elim hx
  | inr a =>
    cases b with
    | inl b =>
      rcases e with ⟨rfl, rfl⟩
      refine ⟨Sum.elim (fun _ => False) (fun _ => True), trivial, id, ?_⟩
      intro x y h hx hy
      cases x <;> cases y
      · exact False.elim hx
      · exact False.elim hx
      · exact ⟨congrArg Sum.inr h.1, congrArg Sum.inl h.2⟩
      · exact False.elim (hy trivial)
    | inr b =>
      obtain ⟨s, ha, hb, cut⟩ := r.bridge e
      refine ⟨Sum.elim (fun _ => s j) s, ha, hb, ?_⟩
      intro x y h hx hy
      cases x <;> cases y
      · exact False.elim (hy hx)
      · rcases h with ⟨rfl, rfl⟩; exact False.elim (hy hx)
      · rcases h with ⟨rfl, rfl⟩; exact False.elim (hy hx)
      · exact ⟨congrArg Sum.inr (cut h hx hy).1, congrArg Sum.inr (cut h hx hy).2⟩

def Tree.link (l : Tree I) (r : Tree J) (i : I) (j : J) : Tree (Sum I J) where
  anchor := .inl i
  nodes := l.nodes.map Sum.inl ++ r.nodes.map Sum.inr
  exhaustive n := by
    cases n with
    | inl n => exact List.mem_append_left _ (List.mem_map.mpr ⟨n, l.exhaustive n, rfl⟩)
    | inr n => exact List.mem_append_right _ (List.mem_map.mpr ⟨n, r.exhaustive n, rfl⟩)
  adj := BlockGlue.link l r i j
  symm := by
    intro x y h
    cases x <;> cases y
    · exact l.symm h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact r.symm h
  connected := by
    let adj := BlockGlue.link l r i j
    have left (a b) : Walk adj (.inl a) (.inl b) :=
      (l.connected a b).lift Sum.inl (fun _ _ h => h)
    have right (a b) : Walk adj (.inr a) (.inr b) :=
      (r.connected a b).lift Sum.inr (fun _ _ h => h)
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact left x y
      | inr y => exact (left x i).append (.cons (show adj (.inl i) (.inr j) from ⟨rfl, rfl⟩) (right j y))
    | inr x =>
      cases y with
      | inl y => exact (right x j).append (.cons (show adj (.inr j) (.inl i) from ⟨rfl, rfl⟩) (left i y))
      | inr y => exact right x y
  bridge := link_bridge l r i j

structure Graph (V : Type u) where
  vertex : V → Prop
  edge : V → V → Prop

def Graph.union (a b : Graph V) : Graph V :=
  ⟨fun v => a.vertex v ∨ b.vertex v, fun u v => a.edge u v ∨ b.edge u v⟩

def OccStep (adj : I → I → Prop) (bag : I → List V) (v : V) (i j : I) : Prop :=
  adj i j ∧ v ∈ bag i ∧ v ∈ bag j

/-- cap bounds the bag size and is one more than the usual width bound. -/
structure Decomposition (G : Graph V) (I : Type u) (cap : Nat) where
  tree : Tree I
  bag : I → List V
  size : ∀ i, (bag i).length ≤ cap
  cover : ∀ v, G.vertex v ↔ ∃ i, v ∈ bag i
  endpoints : ∀ {u v}, G.edge u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  running : ∀ {v i j}, v ∈ bag i → v ∈ bag j →
    Walk (OccStep tree.adj bag v) i j

/-- Join the decompositions on any bags containing their shared vertex. -/
def glue {A B : Graph V} {cap : Nat}
    (l : Decomposition A I cap) (r : Decomposition B J cap)
    (z : V) (i : I) (j : J) (hi : z ∈ l.bag i) (hj : z ∈ r.bag j)
    (only : ∀ v, A.vertex v → B.vertex v → v = z) :
    Decomposition (A.union B) (Sum I J) cap where
  tree := l.tree.link r.tree i j
  bag := Sum.elim l.bag r.bag
  size n := by cases n with
    | inl x => exact l.size x
    | inr x => exact r.size x
  cover v := by
    constructor
    · rintro (hl | hr)
      · obtain ⟨x, hx⟩ := (l.cover v).1 hl
        exact ⟨.inl x, hx⟩
      · obtain ⟨x, hx⟩ := (r.cover v).1 hr
        exact ⟨.inr x, hx⟩
    · rintro ⟨x, hx⟩
      cases x with
      | inl x => exact Or.inl ((l.cover v).2 ⟨x, hx⟩)
      | inr x => exact Or.inr ((r.cover v).2 ⟨x, hx⟩)
  endpoints := by
    rintro u v (hl | hr)
    · obtain ⟨x, hu, hv⟩ := l.endpoints hl
      exact ⟨.inl x, hu, hv⟩
    · obtain ⟨x, hu, hv⟩ := r.endpoints hr
      exact ⟨.inr x, hu, hv⟩
  running := by
    intro v x y hx hy
    let t := l.tree.link r.tree i j
    let bag := Sum.elim l.bag r.bag
    let adj := OccStep t.adj bag v
    have left (a b) (ha : v ∈ l.bag a) (hb : v ∈ l.bag b) :
        Walk adj (.inl a) (.inl b) :=
      (l.running ha hb).lift Sum.inl (fun _ _ h => h)
    have right (a b) (ha : v ∈ r.bag a) (hb : v ∈ r.bag b) :
        Walk adj (.inr a) (.inr b) :=
      (r.running ha hb).lift Sum.inr (fun _ _ h => h)
    have shared (a b) (ha : v ∈ l.bag a) (hb : v ∈ r.bag b) : v = z :=
      only v ((l.cover _).2 ⟨a, ha⟩) ((r.cover _).2 ⟨b, hb⟩)
    cases x with
    | inl x =>
      cases y with
      | inl y => exact left x y hx hy
      | inr y =>
        have eq := shared x y hx hy
        have li := eq.symm ▸ hi
        have rj := eq.symm ▸ hj
        exact (left x i hx li).append (.cons (show adj (.inl i) (.inr j) from ⟨⟨rfl, rfl⟩, li, rj⟩) (right j y rj hy))
    | inr x =>
      cases y with
      | inr y => exact right x y hx hy
      | inl y =>
        have eq := shared y x hy hx
        have li := eq.symm ▸ hi
        have rj := eq.symm ▸ hj
        exact (right x j hx rj).append (.cons (show adj (.inr j) (.inl i) from ⟨⟨rfl, rfl⟩, rj, li⟩) (left i y li hy))

/-- A finite recursive assembly of blocks. Its data record vertices of
intersection; attachment bags and an assembled decomposition are derived. -/
inductive Assembly (V : Type u) (cap : Nat) : Graph V → Type (u + 1) where
  | block {G : Graph V} {I : Type u} (d : Decomposition G I cap) : Assembly V cap G
  | join {A B : Graph V} (left : Assembly V cap A) (right : Assembly V cap B)
      (z : V) (leftMem : A.vertex z) (rightMem : B.vertex z)
      (only : ∀ v, A.vertex v → B.vertex v → v = z) : Assembly V cap (A.union B)

/-- Iterating the one-vertex sum preserves the original cap; the bound does
not depend on the number of pieces. A traversal of a block-cut tree supplies
the joins and the singleton overlap recorded by an assembly. -/
theorem assembled {G : Graph V} {cap : Nat} (pieces : Assembly V cap G) :
    ∃ I : Type u, Nonempty (Decomposition G I cap) := by
  induction pieces with
  | block d => exact ⟨_, ⟨d⟩⟩
  | join a b z ha hb only il ir =>
    obtain ⟨I, ⟨l⟩⟩ := il
    obtain ⟨J, ⟨r⟩⟩ := ir
    obtain ⟨i, hi⟩ := (l.cover z).1 ha
    obtain ⟨j, hj⟩ := (r.cover z).1 hb
    exact ⟨Sum I J, ⟨glue l r z i j hi hj only⟩⟩

end BlockGlue
