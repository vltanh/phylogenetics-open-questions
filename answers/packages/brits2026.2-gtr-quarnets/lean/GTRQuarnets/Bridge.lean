module

public import GTRQuarnets.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

variable {L R : Trinet d} {b : Spectrum d}

theorem contract_left (hR : UnitPairs R) (L : Trinet d) (b : Spectrum d) (i j k : Mode d) :
    contract L R b i j k 0 = L i j k * b k := by
  simp [contract, hR.2.1, mul_ite]

theorem contract_right (hL : UnitPairs L) (R : Trinet d) (b : Spectrum d) (i k l : Mode d) :
    contract L R b i 0 k l = b i * R k l i := by
  simp [contract, hL.2.1, ite_mul]

theorem contract_cross (hL : UnitPairs L) (hR : UnitPairs R) (b : Spectrum d) (i : Mode d) :
    contract L R b i 0 i 0 = b i := by
  rw [contract_left hR, hL.2.1]
  simp

theorem edge_true (hL : UnitPairs L) (hR : UnitPairs R) (hb : ∀ i, 0 < b i) :
    EdgeTest (contract L R b) := by
  intro i j k l
  simp only [contract_cross hL hR, contract_left hR, contract_right hL]
  unfold contract
  apply Finset.sum_congr rfl
  intro a _
  have ha := hb a
  field_simp

theorem edge_crossing (hL : UnitPairs L) (hR : UnitPairs R) (h0 : b 0 = 1)
    (test : EdgeTest (crossing (contract L R b))) : Across (contract L R b) := by
  intro i j k l
  have e := test i k j l
  unfold crossing at e
  have aux : ∀ h, contract L R b h h 0 0 = 1 := by
    intro h
    rw [contract_left hR, hL.1, h0]
    simp
  simpa only [aux, div_one] using e

theorem crossing_tie (hL : UnitPairs L) (hR : UnitPairs R) (h0 : b 0 = 1)
    (hb : ∀ i, 0 < b i) (test : Across (contract L R b)) (k : Mode d) : b k = 1 := by
  have e := test 0 0 k k
  have hp : contract L R b 0 0 k k = 1 := by
    rw [contract_right hL, hR.1, h0]
    simp
  have hs : contract L R b k 0 0 k = b k := by
    rw [contract_right hL, hR.2.2]
    simp
  rw [hp, Finset.sum_eq_single k] at e
  · rw [contract_left hR, hL.2.2, hs] at e
    simp only [ite_true, one_mul] at e
    nlinarith only [hb k, e]
  · intro a _ ha
    rw [contract_left hR, hL.2.2]
    simp [ha]
  · simp

theorem flip_contract (L R : Trinet d) (b : Spectrum d) :
    flipRight (contract L R b) = contract L (reverseLeaves R) b := rfl

theorem nonunit_unique (hL : UnitPairs L) (hR : UnitPairs R)
    (h0 : b 0 = 1) (hb : ∀ i, 0 < b i) (hne : ∃ i, b i ≠ 1) :
    UniqueEdge (contract L R b) := by
  obtain ⟨i, hi⟩ := hne
  refine ⟨edge_true hL hR hb, ?_, ?_⟩
  · intro test
    exact hi (crossing_tie hL hR h0 hb (edge_crossing hL hR h0 test) i)
  · rw [flip_contract]
    intro test
    exact hi (crossing_tie hL hR.reverse h0 hb (edge_crossing hL hR.reverse h0 test) i)

theorem hybrid_parent_unique (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p q : Triangle d) (pb : p.bounded) (late : Bool) (bridge : Spectrum d)
    (h0 : bridge 0 = 1) (hb : ∀ i, 0 < bridge i ∧ bridge i ≤ 1) :
    UniqueEdge (contract (p.norm (productMoment pi phi)) (q.side (productMoment pi phi) late)
      (fun k => p.Z k * bridge k * q.U k)) := by
  let c : Spectrum d := fun k => p.Z k * bridge k * q.U k
  have pc : ∀ i, 0 < c i :=
    fun i => mul_pos (mul_pos (p.Z_pos i) (hb i).1) (q.U_pos i)
  have c0 : c 0 = 1 := by simp [c, p.Z0, q.U0, h0]
  have hL := normalized_pairs h p
  have hR := q.side_pairs h late
  by_cases tie : ∀ i, c i = 1
  · have bad := double_triangle_separation hd h p q pb late bridge (fun i => (hb i).2) tie
    refine ⟨edge_true hL hR pc, ?_, ?_⟩
    · intro test
      have eq := edge_crossing hL hR c0 test
      rw [contract_unit _ _ tie] at eq
      exact bad.1 eq
    · rw [flip_contract]
      intro test
      have eq := edge_crossing hL hR.reverse c0 test
      rw [contract_unit _ _ tie, join_reverse] at eq
      exact bad.2 eq
  · exact nonunit_unique hL hR c0 pc (not_forall.mp tie)

theorem parent_parent_unique (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p q : Triangle d) (s t : Bool) (bridge : Spectrum d)
    (h0 : bridge 0 = 1) (hb : ∀ i, 0 < bridge i ∧ bridge i ≤ 1) :
    UniqueEdge (contract (p.side (productMoment pi phi) s) (q.side (productMoment pi phi) t)
      (fun k => p.U k * bridge k * q.U k)) := by
  apply nonunit_unique (p.side_pairs h s) (q.side_pairs h t)
  · simp [p.U0, q.U0, h0]
  · intro i
    exact mul_pos (mul_pos (p.U_pos i) (hb i).1) (q.U_pos i)
  · obtain ⟨i, _, hi, _⟩ := distinct_modes hd
    exact ⟨i, (two_parents_untied p q hi (hb i).2).ne⟩

end GTRQuarnets
