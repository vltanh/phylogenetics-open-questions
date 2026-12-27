module

public import FixedLeafSymmetry.Upper

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Net

variable {G : Net n}

def trees (G : Net n) : Finset G.V := univ.filter fun x => G.K x = .tree

def chords (G : Net n) := G.incoming.filter fun p => G.K p.1 = .tree

theorem count_trees (G : Net n) : G.trees.card = treeCount n G.rank := by
  have hd (x : G.V) : (G.K x).out =
      (if G.K x = .root then 1 else 0) + 2 * (if G.K x = .tree then 1 else 0) +
      (if G.K x = .ret then 1 else 0) := by cases G.K x <;> simp [Kind.out]
  have h := sum_congr (s₁ := univ) rfl fun x _ => (G.row x).trans (hd x)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, G.root_count] at h
  change G.arcs = 1 + 2 * G.trees.card + G.rank at h
  rw [G.sizes.2, arcCount] at h
  unfold treeCount
  omega

theorem no_root_ret (h : G.Simple) {x y : G.V} (hx : G.K x = .root)
    (hy : G.K y = .ret) : G.w x y = 0 := by
  by_contra hn
  have hm : ∑ z, G.w x z = 1 := by rw [G.row, hx]; rfl
  obtain ⟨a, ha⟩ := unique_weight hm
  have hxy : a = y := by_contra fun he => hn ((ha y).trans (point_ne he))
  subst a
  have paths (v : G.V) (hv : v ≠ x) : G.height y ≤ G.height v := by
    induction v using WellFounded.induction (measure G.height).wf with
    | h v ih =>
      have hpos : ∑ z, G.w z v ≠ 0 := by
        rw [G.col]
        cases hk : G.K v <;> simp [Kind.inn]
        exact (hv (G.stem.unique hk hx)).elim
      obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hpos
      by_cases ep : p = x
      · subst p
        have h' : y = v := by_contra fun he => hp ((ha v).trans (point_ne he))
        rw [h']
      have hc := G.climbs (Nat.pos_of_ne_zero hp)
      exact le_trans (ih p hc ep) hc.le
  have hc : ∑ z, G.w z y = 2 := by rw [G.col, hy]; rfl
  rw [sum_eq_single x] at hc
  · have := h x y
    omega
  · intro z _ hz
    exact Nat.eq_zero_of_not_pos fun he => (G.climbs he).not_ge (paths z hz)
  simp

theorem chord_count (h : G.Simple) : G.rank ≤ G.chords.card := by
  let f (x y : G.V) := if G.K y = .ret then G.w x y else 0
  let g (x y : G.V) := if G.K x = .tree then f x y else 0
  have hsum : (∑ x, ∑ y, f x y) = 2 * G.rank := by
    rw [sum_comm]
    have eq (y) : ∑ x, f x y = 2 * (if G.K y = .ret then 1 else 0) := by
      by_cases hy : G.K y = .ret <;> simp [hy, f, G.col, Kind.inn]
    simp_rw [eq]
    rw [← mul_sum, sum_boole, Nat.cast_id, rank]
  have bound (x : G.V) : (∑ y, f x y) ≤
      (if G.K x = .ret then 1 else 0) + ∑ y, g x y := by
    cases hk : G.K x with
    | tree => simp [g, hk]
    | ret =>
      apply le_add_right
      calc
        _ ≤ ∑ y, G.w x y := sum_le_sum fun _ _ => by unfold f; split <;> omega
        _ = _ := by simp [G.row, hk, Kind.out]
    | root =>
      have ez (y) : f x y = 0 := by
        by_cases hy : G.K y = .ret
        · simp [f, hy, no_root_ret h hk hy]
        simp [f, hy]
      simp [ez]
    | leaf _ =>
      have ez (y) : G.w x y = 0 := Nat.eq_zero_of_le_zero (by
        simpa [hk, Kind.out] using G.w_le_row x y)
      simp [f, ez]
  have cha : G.chords.card = ∑ x, ∑ y, g x y := by
    let pred (z : G.V × G.V) := (0 < G.w z.1 z.2 ∧ G.K z.2 = .ret) ∧ G.K z.1 = .tree
    have hb : G.chords.card = ∑ z, if pred z then 1 else 0 := by
      simp only [chords, incoming, edges, filter_filter, pred, sum_boole, Nat.cast_id]
    rw [hb, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have := h x y
    simp only [pred, g, f]
    split_ifs <;> grind
  have hb := sum_le_sum (s := univ) fun x _ => bound x
  rw [hsum, sum_add_distrib, ← cha, sum_boole, Nat.cast_id] at hb
  change 2 * G.rank ≤ G.rank + _ at hb
  omega

end Net

theorem partition (n r : ℕ) : simple n r = rigid n r + symmetric n r := by
  have h := card_filter_add_card_filter_not
    (s := univ.filter fun x : Tier n r => x.rep.Simple) (fun x => x.rep.Symmetric)
  simpa only [simple_eq, rigid_eq, symmetric_eq, filter_filter, add_comm] using h.symm

end
end FixedLeafSymmetry
