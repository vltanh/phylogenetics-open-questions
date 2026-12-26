module

public import GDLCount.Main
public import GDLCount.JointDefs

@[expose] public section

namespace GDLCount.SpeciesTree

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem cost_linear (s : SpeciesTree) (D L : ℕ) (t : Tree)
    (a : Tree.Assignment s.State t) :
    Tree.cost (vertexCost D) (s.edgeCost L) t a =
      D * s.duplicationCount t a + L * s.lossCount t a := by
  unfold duplicationCount lossCount
  induction t with
  | leaf x =>
      cases hc : a.val.edge <;> simp [Tree.cost, vertexCost, hc]
  | fork l r il ir =>
      simp only [Tree.cost.eq_2]
      rw [il a.2.1, ir a.2.2]
      cases hc : a.1.val.edge <;>
        simp [vertexCost, edgeCost, hc, Nat.mul_add,
          Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem lossCount_lt_radix (s : SpeciesTree) (t : Tree)
    (a : Tree.Assignment s.State t)
    (ha : Tree.Global s.allowed (fun c d => compatible c.val d.val) t a) :
    s.lossCount t a < s.jointRadix t := by
  have h := s.reconciliation_cost_bound 0 1 t a ha
  have h' : s.lossCount t a ≤ t.internal * (2 * s.vertices.card) := by
    simpa [lossCount] using h
  exact Nat.lt_succ_of_le h'

theorem mixed_radix_injective (B d d' l l' : ℕ) (hB : 0 < B)
    (hl : l < B) (hl' : l' < B) :
    B * d + l = B * d' + l' ↔ d = d' ∧ l = l' := by
  constructor
  · intro h
    constructor
    · have hq := congrArg (fun x => x / B) h
      simpa [Nat.mul_add_div hB, Nat.div_eq_of_lt hl,
        Nat.div_eq_of_lt hl'] using hq
    · have hr := congrArg (fun x => x % B) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hl,
        Nat.mod_eq_of_lt hl'] using hr
  · rintro ⟨rfl, rfl⟩
    rfl

theorem joint_histogram_coeff (s : SpeciesTree) (t : Tree)
    (c : s.State) (d l : ℕ) (hl : l < s.jointRadix t) :
    (s.histogram (s.jointRadix t) 1 t c).coeff (s.jointRadix t * d + l) =
      s.numberAtEvents t c d l := by
  classical
  rw [histogram_coeff]
  unfold numberAtCost numberAtEvents
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a ha
  by_cases hg : Tree.Global s.allowed (fun c d => compatible c.val d.val) t a
  · have hactual := s.lossCount_lt_radix t a hg
    have hlin : Tree.cost (vertexCost (s.jointRadix t)) (s.edgeCost 1) t a =
        s.jointRadix t * s.duplicationCount t a + s.lossCount t a := by
      simpa only [one_mul] using s.cost_linear (s.jointRadix t) 1 t a
    have hB : 0 < s.jointRadix t := Nat.zero_lt_succ _
    rw [hlin, mixed_radix_injective (s.jointRadix t)
      (s.duplicationCount t a) d (s.lossCount t a) l hB hactual hl]
  · simp [hg]

/-- One univariate histogram recovers every joint duplication/loss count. -/
theorem joint_count (s : SpeciesTree) (t : Tree)
    (c : s.State) (d l : ℕ) :
    s.numberAtEvents t c d l =
      if l < s.jointRadix t then
        (s.histogram (s.jointRadix t) 1 t c).coeff (s.jointRadix t * d + l)
      else 0 := by
  classical
  by_cases hl : l < s.jointRadix t
  · simp only [hl, ite_true]
    exact (s.joint_histogram_coeff t c d l hl).symm
  · simp only [hl, ite_false]
    unfold numberAtEvents
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    have hb := s.lossCount_lt_radix t a h.1
    exact hl (h.2.2.2 ▸ hb)

end GDLCount.SpeciesTree
