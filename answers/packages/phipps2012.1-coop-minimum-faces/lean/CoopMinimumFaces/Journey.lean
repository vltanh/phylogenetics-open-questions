module

public import CoopMinimumFaces.Boundary

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type} {M : CombinatorialMap D} {x y z a : D} {g : PlaneMap}
  {w : D → ℚ} {p q : List D} {n : ℕ} {t : Fin n → D} {d : MetricTable}

def walk (M : CombinatorialMap D) : D → List D → D → Prop
  | x, [], y => M.SameVertex x y
  | x, a :: r, y => a ∈ M.darts ∧ M.SameVertex x a ∧ walk M (M.rev a) r y

def best (M : CombinatorialMap D) (w : D → ℚ) (x y : D) (c : ℚ) : Prop :=
  (∃ p, walk M x p y ∧ total w p = c) ∧ ∀ p, walk M x p y → c ≤ total w p

def models (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D) (d : MetricTable) : Prop :=
  ∀ i j, best M w (t i) (t j) (d i.val j.val)

@[simp] theorem total_nil (w : D → ℚ) : total w [] = 0 := rfl
@[simp] theorem total_cons (w : D → ℚ) (a : D) (p : List D) :
    total w (a :: p) = w a + total w p := rfl
@[simp] theorem total_append (w : D → ℚ) (p q : List D) :
    total w (p ++ q) = total w p + total w q := by simp [total]

namespace walk

theorem start (hp : walk M x p y) (h : M.SameVertex z x) : walk M z p y := by
  cases p with
  | nil => exact h.trans hp
  | cons a p => exact ⟨hp.1, h.trans hp.2.1, hp.2.2⟩

theorem stop (hp : walk M x p y) (h : M.SameVertex y z) : walk M x p z := by
  induction p generalizing x with
  | nil => exact SameCycle.trans hp h
  | cons a p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

theorem append (hp : walk M x p y) (hq : walk M y q z) : walk M x (p ++ q) z := by
  induction p generalizing x with
  | nil => exact hq.start hp
  | cons a p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

theorem active (hp : walk M x p y) {a : D} (ha : a ∈ p) : a ∈ M.darts := by
  induction p generalizing x with
  | nil => simp at ha
  | cons b p ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact hp.1
    · exact ih hp.2.2 h

theorem single (hx : x ∈ M.darts) : walk M x [x] (M.rev x) :=
  ⟨hx, SameCycle.refl _ _, SameCycle.refl _ _⟩

theorem refl (M : CombinatorialMap D) (x : D) : walk M x [] x := SameCycle.refl _ _

theorem cost_nonneg (hp : walk M x p y) (hw : Lengths M w) : 0 ≤ total w p := by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact hw.nonneg (hp.active ha)

theorem backwards (hp : walk M x p y) : walk M y (p.reverse.map M.rev) x := by
  induction p generalizing x with
  | nil => exact SameCycle.symm hp
  | cons a p ih =>
    rw [List.reverse_cons, List.map_append]
    refine (ih hp.2.2).append ?_
    exact ⟨rev_active hp.1, SameCycle.refl _ _, by simpa [walk, M.rev_rev, SameVertex] using hp.2.1.symm⟩

theorem reverse_cost (hp : walk M x p y) (hw : Lengths M w) :
    total w (p.reverse.map M.rev) = total w p := by
  have h : p.map (w ∘ M.rev) = p.map w :=
    List.map_inj_left.mpr fun _ ha => hw.rev (hp.active ha)
  simp [total, List.map_reverse, h]

variable [Finite D]

theorem linked (hp : walk M x p y) : M.Linked x y := by
  induction p generalizing x with
  | nil => exact linked_of_sameVertex hp
  | cons a p ih =>
    exact linked_equivalence.trans (linked_of_sameVertex hp.2.1)
      (linked_equivalence.trans (linked_rev _) (ih hp.2.2))

theorem of_linked (hx : x ∈ M.darts) (h : M.Linked x y) : ∃ p, walk M x p y := by
  have h' := linked_iff.mp h
  clear h
  induction h' with
  | refl => exact ⟨[], refl _ _⟩
  | @tail a b _ h ih =>
    obtain ⟨p, hp⟩ := ih
    rcases h with rfl | rfl
    · exact ⟨_, hp.stop (sameVertex_rot _)⟩
    · exact ⟨_, hp.append (single ((mem_darts_of_linked hp.linked).mp hx))⟩

end walk

theorem best.symm {c : ℚ} (h : best M w x y c) (hw : Lengths M w) : best M w y x c := by
  obtain ⟨p, hp, e⟩ := h.1
  exact ⟨⟨_, hp.backwards, (hp.reverse_cost hw).trans e⟩, fun q hq =>
    (hq.reverse_cost hw) ▸ h.2 _ hq.backwards⟩

theorem best.self (hw : Lengths M w) (x : D) : best M w x x 0 :=
  ⟨⟨[], walk.refl _ _, rfl⟩, fun _ hp => hp.cost_nonneg hw⟩

namespace Coding

variable [Finite D] (C : Coding M g)

theorem follows_of (hx : x ∈ M.darts) (hy : y ∈ M.darts) (hp : walk M x p y) :
    follows g (C.name x) (p.map C.code) (C.name y) := by
  induction p generalizing x with
  | nil => exact (C.name_eq hx hy).mpr hp
  | cons a p ih =>
    refine ⟨C.index_mem hp.1, ((C.name_eq hx hp.1).mpr hp.2.1).symm, ?_⟩
    rw [← C.opposite _ hp.1]
    exact ih (rev_active hp.1) hp.2.2

theorem walk_of (hx : x ∈ M.darts) (hy : y ∈ M.darts) {r : List ℕ}
    (hr : follows g (C.name x) r (C.name y)) : ∃ p, walk M x p y ∧ p.map C.code = r := by
  induction r generalizing x with
  | nil => exact ⟨[], (C.name_eq hx hy).mp hr, rfl⟩
  | cons a r ih =>
    obtain ⟨ha, es, hr⟩ := hr
    obtain ⟨b, hb, rfl⟩ := C.index.surjOn ha
    rw [← C.opposite b hb] at hr
    obtain ⟨p, hp, rfl⟩ := ih (rev_active hb) hr
    exact ⟨b :: p, ⟨hb, (C.name_eq hx hb).mp es.symm, hp⟩, rfl⟩

include C in
theorem connected_iff : connected g ↔ joined M := by
  constructor
  · intro h x hx y hy
    obtain ⟨_, hp⟩ := h _ (C.name_mem hx) _ (C.name_mem hy)
    obtain ⟨_, hw, _⟩ := C.walk_of hx hy hp
    exact hw.linked
  · intro h u hu v hv
    obtain ⟨x, hx, rfl⟩ := C.covered u hu
    obtain ⟨y, hy, rfl⟩ := C.covered v hv
    obtain ⟨p, hp⟩ := walk.of_linked hx (h hx hy)
    exact ⟨_, C.follows_of hx hy hp⟩

omit [Finite D] in
theorem total_path (rec : C.records t w) (hp : walk M x p y) :
    pathCost g (p.map C.code) = total w p := by
  unfold pathCost total
  rw [List.map_map, List.map_inj_left.mpr (show ∀ a ∈ p,
    ((fun z => (edgeAt g z).weight) ∘ C.code) a = w a from fun _ ha => rec.2 _ (hp.active ha))]

theorem exact_iff (rec : C.records t w) (hx : x ∈ M.darts) (hy : y ∈ M.darts) (c : ℚ) :
    exactDistance g (C.name x) (C.name y) c ↔ best M w x y c := by
  constructor
  · rintro ⟨⟨r, hr, e⟩, hmin⟩
    obtain ⟨p, hp, rfl⟩ := C.walk_of hx hy hr
    exact ⟨⟨p, hp, (C.total_path rec hp).symm.trans e⟩, fun _ hq =>
      (C.total_path rec hq) ▸ hmin _ (C.follows_of hx hy hq)⟩
  · rintro ⟨⟨p, hp, e⟩, hmin⟩
    refine ⟨⟨_, C.follows_of hx hy hp, (C.total_path rec hp).trans e⟩, ?_⟩
    intro r hr
    obtain ⟨q, hq, rfl⟩ := C.walk_of hx hy hr
    rw [C.total_path rec hq]
    exact hmin _ hq

theorem model_iff (rec : C.records t w) (L : Layout M w t) :
    realizes g d ↔ models M w t d := by
  unfold realizes
  rw [rec.size]
  constructor
  · intro h i j
    exact (C.exact_iff rec (L.live i) (L.live j) _).mp
      (by simpa [rec.at_index i, rec.at_index j] using h _ i.isLt _ j.isLt)
  · intro h i hi j hj
    rw [rec.at_index ⟨i, hi⟩, rec.at_index ⟨j, hj⟩]
    exact (C.exact_iff rec (L.live _) (L.live _) _).mpr (h _ _)

end Coding

namespace Coding

variable [Finite D] (C : Coding M g)

include C in
theorem unwrap (h : diskEmbedded g) (hn : g.terminals.length = n) (h0 : 0 < n) :
    ∃ t : Fin n → D, C.records t C.weight ∧ Layout M C.weight t := by
  obtain ⟨t, rec, live, sep, order⟩ := C.extract h hn
  have hj := C.connected_iff.mp h.2.1
  have plane := (hj.plane (live ⟨0, h0⟩)).mpr (by
    unfold euler
    rw [← C.num_vertices, ← C.num_faces, ← C.num_edges]
    exact h.2.2.2.1)
  exact ⟨t, rec, ⟨⟨fun _ hx => h.2.2.1 _ (in_edges (C.index_mem hx)),
    fun _ hx => C.weight_rev hx⟩, live, sep, order, hj, plane⟩⟩

theorem wrap (L : Layout M w t) (h0 : 0 < n) (rec : C.records t w) : diskEmbedded g := by
  have e : euler M := (L.connect.plane (L.live ⟨0, h0⟩)).mp L.plane
  refine ⟨C.valid, C.connected_iff.mpr L.connect, ?_, ?_, C.terminal_order L h0 rec⟩
  · intro e he
    obtain ⟨a, ha, _, _, rfl⟩ := dart_of_edge he
    obtain ⟨x, hx, rfl⟩ := C.index.surjOn ha
    change 0 ≤ C.weight x
    rw [rec.2 _ hx]
    exact L.nonneg hx
  · rw [C.num_vertices, C.num_faces, C.num_edges]
    exact e

theorem read_tips (h : isCOOP g) (rec : C.records t w) (L : Layout M w t) : tips M t := by
  intro i
  rw [leaf_size, ← C.degree (L.live i), h.2.2 _ (C.name_mem (L.live i)), rec.1]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

include C in
theorem rank_eq : rank g = genusRank M := by rw [rank, C.num_vertices, C.num_edges, genusRank]

theorem mark_iff (L : Layout M w t) (rec : C.records t w) (hx : x ∈ M.darts) :
    C.name x ∈ g.terminals ↔ ∃ i, M.SameVertex (t i) x := by
  rw [rec.1, List.mem_ofFn]
  exact exists_congr fun i => C.name_eq (L.live i) hx

end Coding

end
end CoopMinimumFaces
