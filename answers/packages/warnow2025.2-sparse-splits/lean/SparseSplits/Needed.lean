module
public import SparseSplits.Ring
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

private lemma swap_gap {n i : ℕ} (hn : 6 ≤ n) (hi : i ∈ Icc 1 (n-2)) :
    ∃ p, Layout n p ∧ ¬ correct n p ∧
      ∀ x, (0 < p x → 0 < x) ∧ ∀ k, k ≠ i → (p x ≤ k ↔ x ≤ k) := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hi
  let p (x : ℕ) := if x = i then i+1 else if x = i+1 then i else x
  have lt (x : ℕ) (hx : x < n) : p x < n := by unfold p; split_ifs <;> omega
  have inv (x : ℕ) : p (p x) = x := by unfold p; split_ifs <;> omega
  refine ⟨p, ⟨lt, ?_, fun x hx => ⟨p x, lt x hx, inv x⟩⟩, ?_, ?_⟩
  · intro x y _ _ eq
    exact (inv x).symm.trans ((congrArg p eq).trans (inv y))
  · rintro (eq | ⟨_, eq⟩)
    · have e := eq i (by omega)
      simp [p] at e
    · have e := eq 1 (by decide) (by omega)
      unfold p at e
      split_ifs at e <;> omega
  · intro x
    unfold p
    constructor
    · split_ifs <;> omega
    · intro k ne
      split_ifs <;> omega

theorem needed {n m b : ℕ} (hn : 6 ≤ n) (F : Fin m → Finset ℕ)
    (h : ∀ j, stepCut n id (F j))
    (hr : ∀ p, Layout n p → ¬ correct n p →
      2*b < (univ.filter fun j => ¬ stepCut n p (F j)).card) :
    (n-2) * (2*b+1) ≤ m := by
  unfold stepCut at h
  simp only [id_eq] at h
  choose k pos bound cut using h
  let A (i : ℕ) := univ.filter fun j => k j = i
  have size (i : ℕ) (hi : i ∈ Icc 1 (n-2)) : 2*b+1 ≤ (A i).card := by
    obtain ⟨p, layout, wrong, same⟩ := swap_gap hn hi
    apply (hr p layout wrong).trans_le
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra ne
    apply (mem_filter.mp hj).2
    refine ⟨k j, pos j, bound j, ?_⟩
    rcases cut j with left | right
    · exact .inl fun x hx hpx =>
        (left x hx ((same x).1 hpx)).trans ((same x).2 (k j) ne).symm
    · refine .inr fun x hx hpx => (right x hx ((same x).1 hpx)).trans ?_
      rw [lt_iff_not_ge, lt_iff_not_ge, (same x).2 (k j) ne]
  have sep : (↑(Icc 1 (n-2)) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hx hy =>
      ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  calc
    (n-2) * (2*b+1) = ∑ _i ∈ Icc 1 (n-2), (2*b+1) := by simp
    _ ≤ ∑ i ∈ Icc 1 (n-2), (A i).card := sum_le_sum size
    _ = ((Icc 1 (n-2)).biUnion A).card := (card_biUnion sep).symm
    _ ≤ m := by simpa using card_le_univ ((Icc 1 (n-2)).biUnion A)

end SparseSplits
