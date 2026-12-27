module

public import SparseHomoplasy.Pair

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Stage

variable (D : Stage N H t e)

def row (x : Fin n) := D.S.filter fun i => H.bit i x = true
def observed := D.A.image D.row
def nodes := D.U.image D.row
def inRows (x : Fin n) := (parents N x).image D.row
def edge (r s' : Finset (Fin s)) :=
  ∃ x ∈ D.U, ∃ y ∈ D.U, D.row x = r ∧ D.row y = s' ∧ (x, y) ∈ N.arcs

@[simp] lemma mem_row : i ∈ D.row x ↔ i ∈ D.S ∧ H.bit i x = true := mem_filter

lemma distinct (hx : x ∈ D.U) (hy : y ∈ D.U) (eq : D.row x = D.row y) : x = y := by
  have aux (u v : Fin n) (eq : D.row u = D.row v)
      (h : e < (ParentalLossSites H D.S u v).card) : False := by
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨si, bu, bv⟩ := mem_filter.mp hi
    have : i ∈ D.row v := eq ▸ (D.mem_row.mpr ⟨si, bu⟩ : i ∈ D.row u)
    rw [(D.mem_row.mp this).2] at bv
    contradiction
  by_contra ne
  exact (D.gap hx hy ne).elim (aux _ _ eq) (aux _ _ eq.symm)

@[simp] lemma root_row : D.row N.root = ∅ := by
  ext i
  simp only [mem_row, notMem_empty, iff_false]
  rintro ⟨hi, b⟩
  rw [(D.clean _ hi).1] at b
  contradiction

lemma incoming (hx : x ∈ D.U) (a : (p, x) ∈ N.arcs) : p ∈ D.U.erase x :=
  mem_erase.mpr ⟨ne_of_apply_ne t (ne_of_lt (D.clock.rise _ _ a)), D.up _ _ a hx⟩

def drop (hx : x ∈ D.A) (leaf : Terminal N D.U x) (nr : x ≠ N.root) :
    Stage N H t e where
  U := D.U.erase x
  A := D.A.erase x ∪ parents N x
  S := D.S
  clock := D.clock
  branch := D.branch
  root := mem_union_left _ (mem_erase.mpr ⟨nr.symm, D.root⟩)
  active := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨ne, h⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨ne, D.active h⟩
    exact D.incoming (D.active hx) (mem_parents.mp h)
  up := by
    intro p y a hy
    have h := (mem_erase.mp hy).2
    exact mem_erase.mpr ⟨fun e => leaf _ h (e ▸ a), D.up _ _ a h⟩
  hidden := by
    intro y hy ny
    obtain ⟨ne, h⟩ := mem_erase.mp hy
    have hn : y ∉ D.A := fun yy => ny (mem_union_left _ (mem_erase.mpr ⟨ne, yy⟩))
    have hid := D.hidden _ h hn
    refine ⟨hid.1, fun z a => mem_erase.mpr ⟨?_, hid.2 _ a⟩⟩
    rintro rfl
    exact ny (mem_union_right _ (mem_parents.mpr a))
  clean := D.clean
  markers := fun v hv => D.markers v (mem_erase.mp hv).2
  losses := fun p v hv => D.losses p v (mem_erase.mp hv).2

lemma nodes_drop (hx : x ∈ D.A) (leaf : Terminal N D.U x) (nr : x ≠ N.root) :
    D.nodes = insert (D.row x) (D.drop hx leaf nr).nodes := by
  change D.U.image D.row = insert _ ((D.U.erase x).image D.row)
  rw [← image_insert, insert_erase (D.active hx)]

lemma observed_erase (hx : x ∈ D.A) :
    (D.A.erase x).image D.row = D.observed.erase (D.row x) := by
  ext r
  simp only [observed, mem_erase, mem_image]
  constructor
  · rintro ⟨y, ⟨ne, hy⟩, rfl⟩
    exact ⟨fun eq => ne (D.distinct (D.active hy) (D.active hx) eq), y, hy, rfl⟩
  · rintro ⟨ne, y, hy, rfl⟩
    exact ⟨y, ⟨fun eq => ne (congrArg D.row eq), hy⟩, rfl⟩

lemma observed_drop (hx : x ∈ D.A) (leaf : Terminal N D.U x) (nr : x ≠ N.root) :
    (D.drop hx leaf nr).observed = D.observed.erase (D.row x) ∪ D.inRows x := by
  change (D.A.erase x ∪ parents N x).image D.row = _
  rw [image_union, D.observed_erase hx]
  rfl

lemma edge_drop (hx : x ∈ D.A) (leaf : Terminal N D.U x) (nr : x ≠ N.root)
    (a b : Finset (Fin s)) :
    D.edge a b ↔ (D.drop hx leaf nr).edge a b ∨ (a ∈ D.inRows x ∧ D.row x = b) := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl, rfl, ar⟩
    by_cases eq : v = x
    · subst v
      exact .inr ⟨mem_image.mpr ⟨u, mem_parents.mpr ar, rfl⟩, rfl⟩
    have ne : u ≠ x := fun h => leaf _ hv (h ▸ ar)
    exact .inl ⟨u, mem_erase.mpr ⟨ne, hu⟩, v, mem_erase.mpr ⟨eq, hv⟩, rfl, rfl, ar⟩
  · rintro (⟨u, hu, v, hv, rfl, rfl, ar⟩|⟨h, rfl⟩)
    · exact ⟨u, (mem_erase.mp hu).2, v, (mem_erase.mp hv).2, rfl, rfl, ar⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    have a := mem_parents.mp hp
    exact ⟨p, D.up _ _ a (D.active hx), x, D.active hx, rfl, rfl, a⟩

lemma normal_in (a : (p, x) ∈ N.arcs) (h : (parents N x).card = 1) :
    D.inRows x = {D.row p} := by
  ext r
  constructor
  · intro hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    rw [normal_parent h (mem_parents.mp hq) a]
    exact mem_singleton_self _
  · intro hr
    exact mem_image.mpr ⟨p, mem_parents.mpr a, (mem_singleton.mp hr).symm⟩

lemma normal_row (a : (p, x) ∈ N.arcs) (h : (parents N x).card = 1) :
    D.row p = D.row x \ OriginSites H D.S x := by
  ext i
  simp only [mem_row, mem_sdiff, OriginSites, mem_filter]
  constructor
  · rintro ⟨si, bp⟩
    have cl := D.clean _ si
    refine ⟨⟨si, (cl.2.2.1 _ _ a h).mpr (.inl bp)⟩, ?_⟩
    rintro ⟨_, o⟩
    exact no_return D.clock.acyclic a (origin_reach D.clock cl o bp)
  · rintro ⟨⟨si, bx⟩, no⟩
    exact ⟨si, (((D.clean _ si).2.2.1 _ _ a h).mp bx).resolve_right (fun o => no ⟨si, o⟩)⟩

def strip (leaf : Terminal N D.U x) (hh : 2 ≤ (parents N x).card) : Stage N H t e where
  U := D.U
  A := D.A
  S := D.S \ OriginSites H D.S x
  clock := D.clock
  branch := D.branch
  root := D.root
  active := D.active
  up := D.up
  hidden := D.hidden
  clean := fun i hi => D.clean i (mem_sdiff.mp hi).1
  markers := by
    intro v hv n
    refine lt_of_lt_of_le (D.markers v hv n) (card_le_card ?_)
    intro i hi
    obtain ⟨si, o⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨si, ?_⟩, o⟩
    intro h
    have eq := Option.some.inj (o.symm.trans (mem_filter.mp h).2)
    rw [eq] at n
    omega
  losses := by
    intro p v hv h hp
    refine lt_of_lt_of_le (D.losses p v hv h hp) (card_le_card ?_)
    intro i hi
    obtain ⟨si, bp, bv⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨si, ?_⟩, bp, bv⟩
    intro ho
    have a := mem_parents.mp hp
    have eq := D.terminal_bit leaf (D.up _ _ a hv) si (mem_filter.mp ho).2 bp
    exact leaf _ hv (eq ▸ a)

lemma row_strip (leaf : Terminal N D.U x) (hh : 2 ≤ (parents N x).card) :
    (D.strip leaf hh).row x = D.row x \ OriginSites H D.S x := by
  ext i
  simp only [mem_row, strip, mem_sdiff]
  tauto

lemma row_other (leaf : Terminal N D.U x) (hh : 2 ≤ (parents N x).card)
    (hy : y ∈ D.U) (ne : y ≠ x) : (D.strip leaf hh).row y = D.row y := by
  ext i
  simp only [mem_row, strip, mem_sdiff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,
    fun ho => ne (D.terminal_bit leaf hy h.1 (mem_filter.mp ho).2 h.2)⟩, h.2⟩⟩

lemma observed_strip (hx : x ∈ D.A) (leaf : Terminal N D.U x) (hh : 2 ≤ (parents N x).card) :
    (D.strip leaf hh).observed =
    insert (D.row x \ OriginSites H D.S x) (D.observed.erase (D.row x)) := by
  rw [← D.row_strip leaf hh, ← D.observed_erase hx]
  have eq : (D.A.erase x).image (D.strip leaf hh).row = (D.A.erase x).image D.row := by
    exact image_congr fun y hy =>
      D.row_other leaf hh (D.active (mem_erase.mp hy).2) (mem_erase.mp hy).1
  rw [← eq, ← image_insert, insert_erase hx]
  rfl

lemma fresh_strip (hx : x ∈ D.A) (leaf : Terminal N D.U x) (hh : 2 ≤ (parents N x).card) :
    (D.strip leaf hh).row x ∉ D.observed.erase (D.row x) := by
  rw [← D.observed_erase hx]
  intro h
  obtain ⟨y, hy, eq⟩ := mem_image.mp h
  obtain ⟨ne, hy⟩ := mem_erase.mp hy
  rw [← D.row_other leaf hh (D.active hy) ne] at eq
  exact ne ((D.strip leaf hh).distinct (D.active hy) (D.active hx) eq)

lemma sink_strip (hx : x ∈ D.A) (leaf : Terminal N D.U x) (hh : 2 ≤ (parents N x).card)
    (b : Finset (Fin s)) : ¬ (D.strip leaf hh).edge ((D.strip leaf hh).row x) b := by
  rintro ⟨u, hu, v, hv, eq, _, a⟩
  have ux := (D.strip leaf hh).distinct hu (D.active hx) eq
  exact leaf _ hv (ux ▸ a)

lemma hidden_fork (hu : u ∈ D.U) (na : u ∉ D.A) (x : Fin n) :
    ∃ v ∈ D.U.erase x, (u, v) ∈ N.arcs := by
  have hid := D.hidden _ hu na
  obtain ⟨v, hv, w, hw, ne⟩ := two_children D.branch hid.1
  have a := (mem_children.mp hv).1
  have b := (mem_children.mp hw).1
  by_cases h : v = x
  · exact ⟨w, mem_erase.mpr ⟨by exact h ▸ ne.symm, hid.2 _ b⟩, b⟩
  exact ⟨v, mem_erase.mpr ⟨h, hid.2 _ a⟩, a⟩

end Stage

end SparseHomoplasy
