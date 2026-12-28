module

public import CoupledQuartets.Coalescing
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {s : QuartetState v} {a : Label → Slot}

set_option maxRecDepth 1200 in
lemma disjoint_pairs : ∀ p t : Pair, p.val.1 ≠ t.val.1 → p.val.1 ≠ t.val.2 →
    p.val.2 ≠ t.val.1 → p.val.2 ≠ t.val.2 → resolution p = resolution t := by decide

lemma pair_found {A : Finset Label} (h : A.card = 2) : ∃ p : Pair, A = leaves p := by
  obtain ⟨k,l,ne,e⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨⟨(k,l),lt⟩,e⟩
  · exact ⟨⟨(l,k),gt⟩,e.trans (Finset.pair_comm _ _)⟩

lemma both_edges (h : 1 < (active s a 0).card) (k : 1 < (active s a 1).card) :
    ∃ p t, active s a 0 = leaves p ∧ active s a 1 = leaves t ∧ resolution p = resolution t := by
  have d : Disjoint (active s a 0) (active s a 1) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have eq := (Finset.mem_filter.mp hi).2.2.symm.trans (Finset.mem_filter.mp hj).2.2
    exact (by decide : (0:Slot) ≠ 1) eq
  have bd := Finset.card_le_univ (active s a 0 ∪ active s a 1)
  rw [Finset.card_union_of_disjoint d,show Fintype.card Label = 4 by rfl] at bd
  obtain ⟨p,hp⟩ := pair_found (A:=active s a 0) (by omega)
  obtain ⟨t,ht⟩ := pair_found (A:=active s a 1) (by omega)
  refine ⟨p,t,hp,ht,?_⟩
  rw [hp,ht] at d
  have sep (x y : Label) (hx : x ∈ leaves p) (hy : y ∈ leaves t) : x ≠ y := by
    rintro rfl
    exact Finset.disjoint_left.mp d hx hy
  apply disjoint_pairs <;> exact sep _ _ (by simp [leaves]) (by simp [leaves])

lemma pair_hit (N : Network v) {j : Slot} (p : Pair) (e : active s a j = leaves p)
    (i : Resolution) :
    hit N s a j i = (1 - keep N s a j) * (if resolution p = i then 1 else 0) := by
  have hc : pairCount s a j = 1 := by rw [pairCount,e,leaves_card];decide
  unfold hit
  change (if pairCount s a j = 0 then _ else
    _ / _ * ((matching (active s a j) i).card : ℝ)) = _
  rw [e,pair_matching]
  by_cases ht : resolution p = i <;> simp [hc,ht]

theorem edge_order {v : ℕ} (N : Network v) (s : QuartetState v) (a : Label → Slot)
    (i : Resolution) :
    hit N s a 0 i + keep N s a 0 * hit N s a 1 i =
    hit N s a 1 i + keep N s a 1 * hit N s a 0 i := by
  rcases le_or_gt (active s a 0).card 1 with h|h
  · have e := inactive_edge N h i
    simp [e.1,e.2]
  rcases le_or_gt (active s a 1).card 1 with k|k
  · have e := inactive_edge N k i
    simp [e.1,e.2]
  obtain ⟨p,t,hp,ht,eq⟩ := both_edges h k
  rw [pair_hit N p hp,pair_hit N t ht,eq]
  ring

end CoupledQuartets
