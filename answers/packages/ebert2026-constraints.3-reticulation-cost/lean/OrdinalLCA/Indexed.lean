module

public import OrdinalLCA.Cell

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Cell

def start (W : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, span (W j)

abbrev Node (W : ℕ → ℕ) (k : ℕ) := Fin (start W k + 1)

def graph (W : ℕ → ℕ) (k : ℕ) : Edges (start W k + 1) :=
  fun a b => decide (∃ i < k, ∃ x y, a.val = start W i + x ∧ b.val = start W i + y ∧
    arc (W i) x y)

def entrance (W : ℕ → ℕ) (k : ℕ) : Node W k := ⟨0, Nat.zero_lt_succ _⟩

def finish (W : ℕ → ℕ) (k : ℕ) : Node W k := ⟨start W k, Nat.lt_succ_self _⟩

variable {W : ℕ → ℕ} {k i j x y : ℕ} {a b : Node W k}

@[simp] lemma start_zero (W : ℕ → ℕ) : start W 0 = 0 := by simp [start]

lemma start_succ (W : ℕ → ℕ) (i : ℕ) :
    start W (i + 1) = start W i + span (W i) := sum_range_succ _ _

lemma start_mono (W : ℕ → ℕ) : Monotone (start W) := by
  exact fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

lemma within (W : ℕ → ℕ) (hi : i < k) (hx : x ≤ span (W i)) :
    start W i + x ≤ start W k := by
  have h := start_mono W (show i+1 ≤ k from hi)
  rw [start_succ] at h
  omega

def atCell (W : ℕ → ℕ) {k i : ℕ} (hi : i < k) (x : ℕ) (hx : x ≤ span (W i)) : Node W k :=
  ⟨start W i + x, Nat.lt_succ_of_le (within W hi hx)⟩

lemma earlier (W : ℕ → ℕ) (h : i < j) (hx : x < span (W i)) :
    start W i + x < start W j := by
  exact (Nat.add_lt_add_left hx _).trans_le (within W h le_rfl)

lemma unique_cell (W : ℕ → ℕ) (hx : x < span (W i)) (hy : y < span (W j))
    (he : start W i + x = start W j + y) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := earlier W h hx
    omega
  · exact h
  · have := earlier W h hy
    omega

lemma unique_in (W : ℕ → ℕ) (hx : 0 < x) (hx' : x ≤ span (W i)) (hy : 0 < y)
    (hy' : y ≤ span (W j)) (he : start W i + x = start W j + y) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := within W h hx'
    omega
  · exact h
  · have := within W h hy'
    omega

lemma partition (W : ℕ → ℕ) (k v : ℕ) (hv : v < start W k) :
    ∃ i < k, ∃ x < span (W i), v = start W i + x := by
  induction k with
  | zero => simp at hv
  | succ k ih =>
    by_cases h : v < start W k
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, by omega, h⟩
    · rw [start_succ] at hv
      exact ⟨k, by omega, v - start W k, by omega, by omega⟩

lemma incoming (a : Node W k) (h : a ≠ entrance W k) :
    ∃ i < k, ∃ x, 0 < x ∧ x ≤ span (W i) ∧ a.val = start W i + x := by
  have ha : a.val ≠ 0 := fun he => h (Fin.ext he)
  obtain ⟨i, hi, x, hx, he⟩ := partition W k (a.val-1) (by omega)
  exact ⟨i, hi, x+1, by omega, by omega, by omega⟩

lemma graph_iff : graph W k a b = true ↔
    ∃ i < k, ∃ x y, a.val = start W i + x ∧ b.val = start W i + y ∧ arc (W i) x y := by
  simp [graph]

lemma graph_order (W : ℕ → ℕ) (k : ℕ) : Topological (graph W k) := by
  intro a b h
  obtain ⟨i, _, x, y, hx, hy, he⟩ := graph_iff.mp h
  have := (arc_info he).1
  exact Fin.lt_def.mpr (by omega)

lemma graph_out (hi : i < k) (hx : x < span (W i)) (ha : a.val = start W i + x) :
    graph W k a b = true ↔ ∃ y, b.val = start W i + y ∧ arc (W i) x y := by
  constructor
  · intro h
    obtain ⟨j, _, u, v, hu, hv, he⟩ := graph_iff.mp h
    have hw : 0 < W j := by unfold arc at he; omega
    have hj := unique_cell W hx ((arc_info he).2.1.trans (boundaries hw).2) (ha.symm.trans hu)
    subst j
    have := Nat.add_left_cancel (ha.symm.trans hu)
    exact ⟨v, hv, this.symm ▸ he⟩
  · rintro ⟨y, hy, he⟩
    exact graph_iff.mpr ⟨i, hi, x, y, ha, hy, he⟩

lemma graph_in (hi : i < k) (hy : 0 < y) (hy' : y ≤ span (W i))
    (hb : b.val = start W i + y) :
    graph W k a b = true ↔ ∃ x, a.val = start W i + x ∧ arc (W i) x y := by
  constructor
  · intro h
    obtain ⟨j, _, u, v, hu, hv, he⟩ := graph_iff.mp h
    have hj := unique_in W hy hy' ((Nat.zero_le u).trans_lt (arc_info he).1)
      (arc_info he).2.2 (hb.symm.trans hv)
    subst j
    have := Nat.add_left_cancel (hb.symm.trans hv)
    exact ⟨u, hu, this.symm ▸ he⟩
  · rintro ⟨x, hx, he⟩
    exact graph_iff.mpr ⟨i, hi, x, y, hx, hb, he⟩

end Cell
end OrdinalLCA
