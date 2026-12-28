module
public import WernQuartets.Basic
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical
namespace LocalRanks

def rank {n : ℕ} (p : Placement n) (x : Fin n) : ℕ :=
  if x.val = 0 then 3 * p.leftGap + 1
  else if x.val = 1 then 3 * p.rightGap + (if p.cherry then 1 else 2)
  else 3 * (x.val - 1)

def shape {α : Type} (r : α → ℕ) : Rule α :=
  fun a b c d => r a = r b ∨ r c = r d ∨
    max (r a) (r b) < min (r c) (r d) ∨ max (r c) (r d) < min (r a) (r b)

lemma tied {n : ℕ} (p : Placement n) {x y : Fin n} (ne : x ≠ y) :
    rank p x = rank p y ↔ p.cherry = true ∧ x.val < 2 ∧ y.val < 2 := by
  have ho := p.left_le_right
  by_cases hc : p.cherry = true
  · have hs := p.cherry_same hc
    simp only [rank, hc, ite_true, true_and]
    split_ifs <;> omega
  · simp [rank, Bool.eq_false_iff.mpr hc]
    split_ifs <;> omega

lemma no_triple {n : ℕ} (p : Placement n) {x y z : Fin n}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (e : rank p x = rank p y) (f : rank p x = rank p z) : False := by
  have := (tied p xy).mp e
  have := (tied p xz).mp f
  omega

lemma rank_order {n : ℕ} (p : Placement n) {x y : Fin n}
    (lt : rank p x < rank p y)
    (both : x.val < 2 ∧ y.val < 2 ∨ 2 ≤ x.val ∧ 2 ≤ y.val) : x.val < y.val := by
  have ho := p.left_le_right
  unfold rank at lt
  split_ifs at lt <;> omega

private lemma same_order {n : ℕ} (p : Placement n) {x y : Fin n}
    (ne : rank p x ≠ rank p y) :
    placementRank p x < placementRank p y ↔ rank p x < rank p y := by
  have ho := p.left_le_right
  unfold rank at *
  unfold placementRank
  split_ifs at * <;> omega

private lemma hit_slot {n : ℕ} (q : Quartet n) {k : ℕ} (h : ∃ i, (q i).val = k) :
    (q 0).val = k ∨ (q 1).val = k ∨ (q 2).val = k ∨ (q 3).val = k := by
  obtain ⟨i,hi⟩ := h
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

private lemma untied {n : ℕ} (p : Placement n) (q : Quartet n)
    (hn : ¬(p.cherry = true ∧ bothBottom q)) {i j : Fin 4} (ne : q i ≠ q j) :
    rank p (q i) ≠ rank p (q j) := by
  intro eq
  obtain ⟨hc,hi,hj⟩ := (tied p ne).mp eq
  apply hn
  refine ⟨hc, ?_, ?_⟩
  · by_cases h : (q i).val = 0
    · exact ⟨i,h⟩
    · exact ⟨j,by omega⟩
  · by_cases h : (q i).val = 1
    · exact ⟨i,h⟩
    · exact ⟨j,by omega⟩

lemma mem_shape {n : ℕ} (p : Placement n) (q : Quartet n) :
    q ∈ placementProfile p ↔ shape (rank p) (q 0) (q 1) (q 2) (q 3) := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := apart_quartet q
  simp only [placementProfile, Set.mem_ofPred_eq, shape]
  split
  next h =>
    rw [tied p h01, tied p h23]
    by_cases hp : bottomPair q
    · unfold bottomPair at *
      tauto
    · have z := hit_slot q h.2.1
      have o := hit_slot q h.2.2
      have hcross :
          ((q 0).val < 2 ∧ (q 2).val < 2) ∨ ((q 0).val < 2 ∧ (q 3).val < 2) ∨
          ((q 1).val < 2 ∧ (q 2).val < 2) ∨ ((q 1).val < 2 ∧ (q 3).val < 2) := by
        unfold bottomPair at hp
        omega
      have eq : rank p (q 0) = rank p (q 2) ∨ rank p (q 0) = rank p (q 3) ∨
          rank p (q 1) = rank p (q 2) ∨ rank p (q 1) = rank p (q 3) := by
        simp only [tied p h02, tied p h03, tied p h12, tied p h13, h.1, true_and]
        exact hcross
      unfold bottomPair at *
      omega
  next hn =>
    have hu := @untied n p q hn
    simp only [caterpillar, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff, hu h01, hu h23, false_or,
      same_order p (hu h02), same_order p (hu h03), same_order p (hu h12), same_order p (hu h13),
      same_order p (hu h02).symm, same_order p (hu h03).symm,
      same_order p (hu h12).symm, same_order p (hu h13).symm]

lemma resolve_shape {n : ℕ} (p : Placement n) {a b c d : Fin n} (h : Apart a b c d) :
    resolve (placementProfile p) a b c d ↔ shape (rank p) a b c d :=
  (resolve_quad _ h).trans (mem_shape p (quad a b c d h))

end LocalRanks
end WernQuartets
