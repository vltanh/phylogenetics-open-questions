module

public import AllLevelsAPX.Blocks

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {a : Triple} {T : Finset Triple} {k t i j : ℕ}

theorem slotZ_value (hk : 1 ≤ k) :
    slotZ k = if k = 1 then 2 else 4*k-5 := by
  by_cases one : k = 1
  · subst k; decide
  have big : ¬ k ≤ 1 := by omega
  have rail : (generator k).rail = 4*k-5 := by simp [generator, big]; omega
  have sides : markerSides k = List.range (5*k-2) := by
    simp [markerSides, generator, one, big, List.length_flatMap]
    congr 1; omega
  have hit : (generator k).rail ∈ markers k (generator k).rail := by
    simp only [markers, List.mem_filter, sides, List.mem_range, List.length_range]
    have small : (generator k).rail < 5*k-2 := by omega
    exact ⟨small, beq_iff_eq.mpr (List.getElem?_range small)⟩
  unfold slotZ
  cases eq : markers k (generator k).rail with
  | nil => rw [eq] at hit; contradiction
  | cons x xs =>
    have hx : x ∈ markers k (generator k).rail := by simp [eq]
    obtain ⟨lt, h⟩ := List.mem_filter.mp hx
    rw [sides, List.mem_range, List.length_range] at lt
    rw [sides, List.getElem?_range lt, beq_iff_eq, Option.some.injEq] at h
    simp [one, h, rail]

theorem slots (hk : 1 ≤ k) :
    slotX k < (markerSides k).length ∧ slotZ k < (markerSides k).length ∧
      slotH k < (markerSides k).length ∧ slotH k ≠ slotX k ∧ slotH k ≠ slotZ k ∧
      slotX k ≠ slotZ k := by
  rw [slotZ_value hk, slotX, slotH, frame_marker_count k hk]
  split <;> omega

@[simp] theorem vertex_slot (k i : ℕ) : slot k (vertex i) = slotZ k := by
  unfold slot vertex
  split_ifs <;> first | rfl | omega

@[simp] theorem masterX_slot (k i : ℕ) : slot k (masterX i) = slotX k := by
  unfold slot masterX
  split_ifs <;> first | rfl | omega

@[simp] theorem masterZ_slot (k i : ℕ) : slot k (masterZ i) = slotZ k := by
  unfold slot masterZ
  split_ifs <;> first | rfl | omega

@[simp] theorem private_slot (k g i : ℕ) : slot k (privateTaxon g i) = i := by
  have h : privateTaxon g i % 3 = 2 := by unfold privateTaxon; omega
  have base : privateTaxon g i / 3 = Nat.pair g i := by unfold privateTaxon; omega
  simp [slot, h, base]

theorem slot_stamp {x z : ℕ} (g : ℕ) (hx : slot k x = slotX k)
    (hz : slot k z = slotZ k) (s : ℕ) : slot k (stamp k g x z s) = s := by
  simp only [stamp]
  split_ifs with hs ht
  · exact hx.trans hs.symm
  · exact hz.trans ht.symm
  · exact private_slot k g s

theorem marker_profile (ha : a ∈ pattern k) :
    a.1 < (markerSides k).length ∧ a.2.1 < (markerSides k).length ∧
    a.2.2 < (markerSides k).length ∧ Proper a := by
  have hh := (mem_filter.mp ha).1
  simp only [profile, mem_filter, mem_product, mem_range] at hh
  unfold Proper
  omega

theorem proper_rename {f : ℕ → ℕ} (ha : Proper a) (hf : Function.Injective f) :
    Proper (rename a f) := by
  have h1 := hf.ne ha.1.ne
  have h2 := hf.ne ha.2.1
  have h3 := hf.ne ha.2.2
  simp only [Proper, rename, query]
  omega

theorem guard_form {g x z : ℕ} (hx : slot k x = slotX k) (hz : slot k z = slotZ k) :
    WellFormed (guards k g x z) := by
  intro a ha
  rw [guard_image] at ha
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  exact proper_rename (marker_profile hb).2.2.2
    (Function.LeftInverse.injective (g := slot k) (slot_stamp g hx hz))

theorem union_form {S : Finset Triple} (h : WellFormed T) (q : WellFormed S) :
    WellFormed (T ∪ S) := fun a ha => (mem_union.mp ha).elim (h a) (q a)

theorem bi_form {s : Finset ℕ} {f : ℕ → Finset Triple}
    (p : ∀ i ∈ s, WellFormed (f i)) : WellFormed (s.biUnion f) := by
  intro a ha
  obtain ⟨i, hi, hui⟩ := mem_biUnion.mp ha
  exact p i hi a hui

theorem cell_form {D : Digraph} (ok : D.valid) (k : ℕ) (e b : Bool)
    (hi : i < D.A.length) : WellFormed (cell k D e b i) := by
  intro a ha
  rcases mem_insert.mp ha with rfl|g
  · have ne := (arc_valid ok hi).2.2
    simp only [Proper, data, comparison, query, vertex, masterX]
    omega
  · have h (j : ℕ) (z : ℕ) (hz : slot k z = slotZ k) :=
      guard_form (g := i) (masterX_slot k j) hz
    cases e
    · exact union_form (h _ _ (vertex_slot ..)) (h _ _ (vertex_slot ..)) a g
    · exact union_form (union_form (h _ _ (masterZ_slot ..))
        (h _ _ (vertex_slot ..))) (h _ _ (vertex_slot ..)) a g

theorem junction_form (k m : ℕ) : WellFormed (junctions k m) := by
  apply bi_form
  intro j _
  apply bi_form
  intro i _
  let e := arcAt (links m) j
  have h (u v : ℕ) := guard_form (g := m+5*j+i) (masterX_slot k u) (masterZ_slot k v)
  exact union_form (union_form (h e.1 e.1) (h e.1 e.2)) (h e.2 e.2)

theorem cells_form {D : Digraph} (ok : D.valid) (k : ℕ) (e b : Bool) :
    WellFormed (cells k D e b) :=
  bi_form fun _ hi => cell_form ok k e b (mem_range.mp hi)

theorem observations_form {D : Digraph} (ok : D.valid) (k : ℕ) (b : Bool) :
    WellFormed (observations k D b) := by
  rw [observations_parts]
  cases b
  · exact cells_form ok _ _ _
  · exact union_form (cells_form ok _ _ _) (junction_form _ _)

theorem in_support (ha : a ∈ T) (h : touches a t) : t ∈ support T :=
  mem_biUnion.mpr ⟨a, ha, by simpa [touches] using h⟩

theorem support_stamp {g x z : ℕ} (all : Active k) (sub : guards k g x z ⊆ T)
    (hi : i < (markerSides k).length) : stamp k g x z i ∈ support T := by
  obtain ⟨a, ha, h⟩ := all i hi
  rw [guard_image] at sub
  apply in_support (sub (mem_image_of_mem _ ha))
  simp only [rename, touches_query]
  rcases h with rfl|rfl|rfl <;> simp

theorem dense_valid (hi : i ∈ support T) : dense T i < (support T).card :=
  card_lt_card ⟨filter_subset _ _, fun sub =>
    (lt_irrefl i) (mem_filter.mp (sub hi)).2⟩

theorem dense_strict (hi : i ∈ support T) (lt : i < j) : dense T i < dense T j := by
  apply card_lt_card
  refine ⟨?_, fun sub => (lt_irrefl i) (mem_filter.mp (sub (mem_filter.mpr ⟨hi,lt⟩))).2⟩
  intro z hz
  obtain ⟨h, p⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨h, lt_trans p lt⟩

theorem dense_inj : Set.InjOn (dense T) (↑(support T) : Set ℕ) := by
  intro i h j g eq
  rcases lt_trichotomy i j with lt|e|lt
  · exact False.elim ((dense_strict h lt).ne eq)
  · exact e
  · exact False.elim ((dense_strict g lt).ne eq.symm)

theorem dense_tuple (ok : WellFormed T) (ha : a ∈ T) :
    rename a (dense T) = (dense T a.1, dense T a.2.1, dense T a.2.2) := by
  have lt := dense_strict (in_support ha (Or.inl rfl)) (ok a ha).1
  simp [rename, query, min_eq_left lt.le, max_eq_right lt.le]

theorem tuple_inj (ok : WellFormed T) :
    Set.InjOn (fun a => rename a (dense T)) (↑T : Set Triple) := by
  intro a ha b hb eq
  change rename a (dense T) = rename b (dense T) at eq
  rw [dense_tuple ok ha, dense_tuple ok hb] at eq
  simp only [Prod.mk.injEq] at eq
  apply Prod.ext
  · exact dense_inj (in_support ha (Or.inl rfl)) (in_support hb (Or.inl rfl)) eq.1
  · apply Prod.ext
    · exact dense_inj (in_support ha (Or.inr (Or.inl rfl))) (in_support hb (Or.inr (Or.inl rfl))) eq.2.1
    · exact dense_inj (in_support ha (Or.inr (Or.inr rfl))) (in_support hb (Or.inr (Or.inr rfl))) eq.2.2

theorem renumber_count (ok : WellFormed T) : (renumbered T).card = T.card :=
  card_image_of_injOn (tuple_inj ok)

theorem renumber_score (ok : WellFormed T) (N : Network) :
    score N (renumbered T) = (T.filter (accepts N T)).card := by
  change ((T.image (fun a => rename a (dense T))).filter (displayed N)).card = _
  rw [filter_image]
  exact card_image_of_injOn ((tuple_inj ok).mono (filter_subset _ _))

end AllLevelsAPX
