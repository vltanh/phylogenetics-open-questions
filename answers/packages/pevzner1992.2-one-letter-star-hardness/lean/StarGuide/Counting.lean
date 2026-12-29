module

public import StarGuide.Defs

@[expose] public section
namespace StarGuide

open Finset
open scoped BigOperators

lemma sum_offdiag_const {r : ℕ} (i : Fin r) (c : ℤ) :
    (∑ j : Fin r, if i = j then 0 else c) = ((r : ℤ) - 1) * c := by
  have h : (∑ j : Fin r, if i = j then 0 else c) + c = (r : ℤ) * c := by
    calc
      _ = (∑ j : Fin r, if i = j then 0 else c) +
          ∑ j : Fin r, if i = j then c else 0 := by simp
      _ = ∑ j : Fin r, ((if i = j then 0 else c) + (if i = j then c else 0)) :=
        (sum_add_distrib).symm
      _ = ∑ _j : Fin r, c := by
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = _ := by simp
  nlinarith

lemma total_offdiag_const (t r : ℕ) (c : ℤ) :
    (∑ _b : Fin t, ∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else c) =
      leafPairCount t r * c := by
  simp only [sum_offdiag_const]
  simp [leafPairCount, leafCount]
  ring

lemma endpoint_incidence {t r : ℕ} (f : Vertex t r → ℤ) :
    (∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r,
      if i = j then 0 else f (b, i) + f (b, j)) =
        2 * ((r : ℤ) - 1) * ∑ v : Vertex t r, f v := by
  have hleft : (∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r,
      if i = j then 0 else f (b, i)) =
        ((r : ℤ) - 1) * ∑ v : Vertex t r, f v := by
    simp only [sum_offdiag_const, Fintype.sum_prod_type, mul_sum]
  have hright : (∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r,
      if i = j then 0 else f (b, j)) =
        ((r : ℤ) - 1) * ∑ v : Vertex t r, f v := by
    calc
      _ = ∑ b : Fin t, ∑ j : Fin r, ∑ i : Fin r,
          if i = j then 0 else f (b, j) := by
        apply sum_congr rfl
        intro b _
        exact sum_comm
      _ = ∑ b : Fin t, ∑ j : Fin r, ((r : ℤ) - 1) * f (b, j) := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro j _
        simpa only [eq_comm] using sum_offdiag_const j (f (b, j))
      _ = _ := by simp only [Fintype.sum_prod_type, mul_sum]
  have hsplit : (∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r,
      if i = j then 0 else f (b, i) + f (b, j)) =
      (∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else f (b, i)) +
      (∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else f (b, j)) := by
    have hpoint (b : Fin t) (i j : Fin r) :
        (if i = j then 0 else f (b, i) + f (b, j)) =
          (if i = j then 0 else f (b, i)) + (if i = j then 0 else f (b, j)) := by
      split_ifs <;> simp
    simp_rw [hpoint, sum_add_distrib]
  rw [hsplit, hleft, hright]
  ring

lemma guide_distinct {t r : ℕ} (p : Guide t r) (v : Vertex t r) :
    p none ≠ p (some v) := by
  intro h
  exact Option.some_ne_none v (p.injective h).symm

lemma leaf_distinct {t r : ℕ} (p : Guide t r) (b : Fin t) {i j : Fin r} (hne : i ≠ j) :
    p (some (b, i)) ≠ p (some (b, j)) := by
  intro heq
  have h := Option.some.inj (p.injective heq)
  exact hne (congrArg Prod.snd h)

lemma hub_indicator_total {t r : ℕ} (p : Guide t r) :
    hubIndicator (p none) + (∑ v : Vertex t r, hubIndicator (p (some v))) = 1 := by
  have h := Equiv.sum_comp p (fun x : Node t r => hubIndicator x)
  rw [Fintype.sum_option] at h
  refine h.trans ?_
  rw [Fintype.sum_option]
  simp [hubIndicator]

lemma hub_leaf_count {t r : ℕ} (p : Guide t r) (hp : p none ≠ none) :
    (∑ v : Vertex t r, hubIndicator (p (some v))) = 1 := by
  have h := hub_indicator_total p
  simpa [hubIndicator, hp] using h

lemma fixed_hub_some {t r : ℕ} (p : Guide t r) (hp : p none = none) (v : Vertex t r) :
    ∃ w, p (some v) = some w := by
  cases h : p (some v) with
  | some w => exact ⟨w, rfl⟩
  | none =>
    have heq : p (some v) = p none := h.trans hp.symm
    exact False.elim (Option.some_ne_none v (p.injective heq))

lemma fixed_hub_optionCongr {t r : ℕ} (p : Guide t r) (hp : p none = none) :
    p = hubGuide p.removeNone := by
  apply Equiv.ext
  intro x
  cases x with
  | none => simpa [hubGuide] using hp
  | some v =>
    have h := p.removeNone_some (fixed_hub_some p hp v)
    change p (some v) = some (p.removeNone v)
    exact h.symm

lemma parameter_bounds {t r : ℕ} (ht : 2 ≤ t) (hr : 3 ≤ r) :
    0 < leafCount t r ∧ 0 ≤ communicationWeight t r ∧
      leafPairCount t r < 2 * leafCount t r * (leafCount t r - (r : ℤ)) := by
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hr' : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hN : 2 * (r : ℤ) ≤ leafCount t r := by
    unfold leafCount
    nlinarith
  have hpos : 0 < leafCount t r := by linarith
  have hweight : 0 ≤ communicationWeight t r := by unfold communicationWeight; linarith
  have hc : (r : ℤ) - 1 < 2 * (leafCount t r - (r : ℤ)) := by linarith
  have hm := mul_lt_mul_of_pos_left hc hpos
  refine ⟨hpos, hweight, ?_⟩
  unfold leafPairCount
  nlinarith

end StarGuide
