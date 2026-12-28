module

public import CoopSplitRefinement.Paths

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

structure Plan (m : ℕ) where
  graph : Graph m
  base : ℕ
  order : Fin graph.length → List (Fin m)
  below : coreBelow graph base
  valid : ValidOrders graph order

namespace Plan

variable (P : Plan m) (j : Fin P.graph.length)

abbrev result := refined P.graph P.base P.order
abbrev source := (P.graph.get j).tail
abbrev sink := (P.graph.get j).head
abbrev size := (P.order j).length

lemma old : P.source j < P.base ∧ P.sink j < P.base :=
  P.below _ (P.graph.get_mem j)

lemma nonempty : 0 < P.size j := List.length_pos_iff.mpr (P.valid j).2.2

lemma bounded : P.size j ≤ m := by
  have h := card_le_univ (P.order j).toFinset
  rwa [Fintype.card_fin, List.toFinset_card_of_nodup (P.valid j).1] at h

def fresh (k : ℕ) := P.base + (m+1) * j.val + k

def node (k : ℕ) : ℕ :=
  if k = 0 then P.source j else if k = P.size j then P.sink j
  else P.fresh j (k-1)

def pts := P.source j :: (((List.range (P.size j - 1)).map (P.fresh j)) ++ [P.sink j])

def pieces : Graph m :=
  (List.zip (List.zip (P.pts j) (P.pts j).tail) (P.order j)).map
    fun ((x,y),t) => ⟨x,y,{t}⟩

@[simp] lemma first : P.node j 0 = P.source j := by simp [node]

@[simp] lemma last : P.node j (P.size j) = P.sink j := by
  simp [node, (P.nonempty j).ne']

lemma length_pts : (P.pts j).length = P.size j + 1 := by
  have h := P.nonempty j
  simp only [pts, List.length_cons, List.length_append, List.length_map, List.length_range,
    List.length_nil]
  omega

lemma pts_node (k : ℕ) (h : k < (P.pts j).length) : (P.pts j)[k] = P.node j k := by
  rw [P.length_pts] at h
  cases k with
  | zero => exact (P.first j).symm
  | succ i =>
    simp only [pts, List.getElem_cons_succ, node, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hi : i+1 = P.size j
    · rw [ite_eq_left hi, List.getElem_append_right (by simp; omega)]
      simp [← hi]
    · rw [ite_eq_right hi, List.getElem_append_left (by simp; omega),
        List.getElem_map, List.getElem_range]

lemma length_pieces : (P.pieces j).length = P.size j := by
  simp [pieces, P.length_pts, size]

lemma pieces_node (k : ℕ) (h : k < (P.pieces j).length) :
    (P.pieces j)[k] =
      ⟨P.node j k, P.node j (k+1), {(P.order j)[k]'(by rwa [P.length_pieces] at h)}⟩ := by
  simp only [pieces, List.getElem_map, List.getElem_zip, List.getElem_tail, P.pts_node]

lemma member (e : Edge m) :
    e ∈ P.result ↔ ∃ j, ∃ k, ∃ hk : k < P.size j,
      e = ⟨P.node j k, P.node j (k+1), {(P.order j)[k]}⟩ := by
  change e ∈ (List.finRange P.graph.length).flatMap P.pieces ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, k, by rwa [P.length_pieces] at hk, P.pieces_node i k hk⟩
  · rintro ⟨i, k, h, rfl⟩
    exact ⟨i, List.mem_finRange _, List.mem_iff_getElem.mpr
      ⟨k, by rwa [P.length_pieces], P.pieces_node i k _⟩⟩

lemma fresh_inj {i j : Fin P.graph.length} {k l : ℕ} (hk : k < m) (hl : l < m)
    (h : P.fresh i k = P.fresh j l) : i = j ∧ k = l := by
  unfold fresh at h
  have same : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · have b := Nat.mul_le_mul_left (m+1) h'
      rw [Nat.mul_succ] at b
      omega
    · exact h'
    · have b := Nat.mul_le_mul_left (m+1) h'
      rw [Nat.mul_succ] at b
      omega
  subst j
  exact ⟨rfl, by omega⟩

lemma middle_unique {i j : Fin P.graph.length} {k l : ℕ}
    (hk : 0 < k ∧ k < P.size i) (hl : 0 < l ∧ l < P.size j)
    (h : P.node i k = P.node j l) : i = j ∧ k = l := by
  rw [node, ite_eq_right hk.1.ne', ite_eq_right hk.2.ne, node, ite_eq_right hl.1.ne', ite_eq_right hl.2.ne] at h
  have bi := P.bounded i
  have bj := P.bounded j
  obtain ⟨e, f⟩ := P.fresh_inj (by omega) (by omega) h
  exact ⟨e, by omega⟩

lemma middle_high {k : ℕ} (hk : 0 < k ∧ k < P.size j) : P.base ≤ P.node j k := by
  rw [node, ite_eq_right hk.1.ne', ite_eq_right hk.2.ne]
  unfold fresh
  omega

def pref (w : Fin m → ℝ≥0) (k : ℕ) := (((P.order j).take k).map w).sum
def suff (w : Fin m → ℝ≥0) (k : ℕ) := (((P.order j).drop k).map w).sum

lemma part (k : ℕ) : P.pref j w k + P.suff j w k = ∑ t ∈ (P.graph.get j).labels, w t := by
  rw [← (P.valid j).2.1, List.sum_toFinset w (P.valid j).1]
  unfold pref suff
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

lemma pref_succ {k : ℕ} (hk : k < P.size j) :
    P.pref j w (k+1) = P.pref j w k + w (P.order j)[k] := by
  unfold pref
  rw [← List.take_concat_get' _ _ hk, List.map_append, List.sum_append]
  simp

lemma suff_succ {k : ℕ} (hk : k < P.size j) :
    P.suff j w k = w (P.order j)[k] + P.suff j w (k+1) := by
  unfold suff
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]

lemma next {k : ℕ} (hk : k < P.size j) :
    PathWeight P.result w (P.node j k) (P.node j (k+1)) (w (P.order j)[k]) := by
  have e : LabelStep P.result (P.node j k) (P.node j (k+1)) {(P.order j)[k]} :=
    ⟨_, (P.member _).mpr ⟨j, k, hk, rfl⟩, rfl, .inl ⟨rfl, rfl⟩⟩
  simpa using e.path (w := w)

lemma to_node {k : ℕ} (hk : k ≤ P.size j) :
    PathWeight P.result w (P.source j) (P.node j k) (P.pref j w k) := by
  induction k with
  | zero => simpa [pref] using PathWeight.nil (G := P.result) (w := w) (P.source j)
  | succ k ih =>
    rw [P.pref_succ j hk]
    exact (ih (by omega)).join (P.next j hk)

lemma from_node {k : ℕ} (hk : k ≤ P.size j) :
    PathWeight P.result w (P.node j k) (P.sink j) (P.suff j w k) := by
  induction hk using Nat.decreasingInduction with
  | self => simpa [suff] using PathWeight.nil (G := P.result) (w := w) (P.sink j)
  | of_succ k hk ih =>
    rw [P.suff_succ j hk]
    exact (P.next j hk).join ih

lemma lift (h : PathWeight P.graph w x y a) : PathWeight P.result w x y a := by
  apply h.lift
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  have p := P.from_node (w := w) i (Nat.zero_le _)
  rw [P.first] at p
  rw [← P.part i 0, show P.pref i w 0 = 0 by simp [pref], zero_add]
  exact p

end Plan

end

end CoopSplitRefinement
