module

public import StarGuide.Alignment

@[expose] public section
namespace StarGuide

open Finset
open scoped BigOperators

lemma within_nonneg {t r : ℕ} (p : Guide t r) {w : Node t r → Node t r → ℤ}
    (hw : ∀ x y, 0 ≤ w x y) : 0 ≤ withinSum p w := by
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split_ifs
  · exact le_rfl
  · exact hw _ _

lemma within_mono {t r : ℕ} (p : Guide t r) {u v : Node t r → Node t r → ℤ}
    (h : ∀ x y, u x y ≤ v x y) : withinSum p u ≤ withinSum p v := by
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · exact h _ _

theorem bad_count_bounds {t r : ℕ} (G : Graph t r) (p : Guide t r) :
    0 ≤ badCount G p ∧ badCount G p ≤ leafPairCount t r := by
  refine ⟨within_nonneg p (missing_nonneg G), ?_⟩
  have h := within_mono p (missing_le_one G)
  simpa only [badCount, withinSum, total_offdiag_const, mul_one] using h

theorem hub_score_identity {t r : ℕ} (D : ℤ) (G : Graph t r)
    (s : Equiv.Perm (Vertex t r)) :
    canonicalScore D G (hubGuide s) = baseline D t r + badCount G (hubGuide s) := by
  have hs : spokeSum (hubGuide s) (letterDistance D G) = leafCount t r * D := by
    simp [spokeSum, hubGuide, letter_hub, leafCount]
  have hpoint (b : Fin t) (i j : Fin r) :
      (if i = j then 0 else letterDistance D G
        ((hubGuide s) (some (b, i))) ((hubGuide s) (some (b, j)))) =
      (if i = j then 0 else D + 1) +
        (if i = j then 0 else missing G
          ((hubGuide s) (some (b, i))) ((hubGuide s) (some (b, j)))) := by
    by_cases hij : i = j
    · simp [hij]
    · have hp : (b, i) ≠ (b, j) := fun h => hij (congrArg Prod.snd h)
      have hxy : s (b, i) ≠ s (b, j) := fun h => hp (s.injective h)
      simpa [hubGuide, hij] using letter_real D G hxy
  have hi : withinSum (hubGuide s) (letterDistance D G) =
      leafPairCount t r * (D + 1) + badCount G (hubGuide s) := by
    unfold withinSum badCount
    simp_rw [hpoint, sum_add_distrib]
    rw [total_offdiag_const]
    rfl
  unfold canonicalScore guideScore baseline
  rw [hs, hi]
  ring

lemma nonhub_spoke_lower {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r)
    (hp : p none ≠ none) :
    leafCount t r * (D + 1) - 1 ≤ spokeSum p (letterDistance D G) := by
  have hpoint (v : Vertex t r) :
      D + 1 - hubIndicator (p (some v)) ≤ letterDistance D G (p none) (p (some v)) := by
    have h := letter_with_hub_correction D G (guide_distinct p v)
    simp only [hubIndicator, ite_eq_right hp] at h
    unfold hubIndicator
    linarith
  have hs := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Vertex t r))) => hpoint v)
  simpa [spokeSum, sum_sub_distrib, leafCount, hub_leaf_count p hp] using hs

lemma nonhub_within_lower {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r)
    (hp : p none ≠ none) :
    (D + 1) * leafPairCount t r ≤ withinSum p (letterDistance D G) + 2 * ((r : ℤ) - 1) := by
  have hpoint (b : Fin t) (i j : Fin r) :
      (if i = j then 0 else D + 1) ≤
      (if i = j then 0 else letterDistance D G (p (some (b, i))) (p (some (b, j)))) +
      (if i = j then 0 else
        hubIndicator (p (some (b, i))) + hubIndicator (p (some (b, j)))) := by
    by_cases hij : i = j
    · simp [hij]
    · have h := letter_with_hub_correction D G (leaf_distinct p b hij)
      simp only [ite_eq_right hij]
      linarith
  have hs := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin t))) =>
    sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) =>
      sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin r))) => hpoint b i j)))
  rw [total_offdiag_const] at hs
  simp_rw [sum_add_distrib] at hs
  rw [endpoint_incidence (fun v : Vertex t r => hubIndicator (p (some v))),
    hub_leaf_count p hp] at hs
  change leafPairCount t r * (D + 1) ≤
    withinSum p (letterDistance D G) + 2 * ((r : ℤ) - 1) * 1 at hs
  nlinarith

theorem nonhub_score_gap {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (hp : p none ≠ none)
    (a : Alignment t r) :
    baseline D t r + 2 * leafCount t r * (leafCount t r - (r : ℤ)) ≤
      alignmentScore D G p a := by
  have hs := nonhub_spoke_lower D G p hp
  have hi := nonhub_within_lower D G p hp
  have hweight := (parameter_bounds ht hr).2.1
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * communicationWeight t r by linarith)
  have hid : 2 * communicationWeight t r * (leafCount t r * (D + 1) - 1) +
      (D + 1) * leafPairCount t r - 2 * ((r : ℤ) - 1) =
      baseline D t r + 2 * leafCount t r * (leafCount t r - (r : ℤ)) := by
    unfold baseline communicationWeight
    ring
  have hc : baseline D t r + 2 * leafCount t r * (leafCount t r - (r : ℤ)) ≤
      canonicalScore D G p := by
    rw [← hid]
    unfold canonicalScore guideScore
    linarith
  exact hc.trans (canonical_is_minimum G ht hr hD p a)

theorem every_hub_beats_nonhub {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D)
    (s : Equiv.Perm (Vertex t r)) (p : Guide t r) (hp : p none ≠ none)
    (a : Alignment t r) :
    alignmentScore D G (hubGuide s) (oneColumn t r) < alignmentScore D G p a := by
  rw [one_column_attains, hub_score_identity]
  have hb := (bad_count_bounds G (hubGuide s)).2
  have hg := (parameter_bounds ht hr).2.2
  have hn := nonhub_score_gap G ht hr hD p hp a
  linarith

theorem normalize_guide {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r) :
    ∃ s : Equiv.Perm (Vertex t r),
      alignmentScore D G (hubGuide s) (oneColumn t r) ≤ alignmentScore D G p a := by
  by_cases hp : p none = none
  · refine ⟨p.removeNone, ?_⟩
    rw [one_column_attains, ← fixed_hub_optionCongr p hp]
    exact canonical_is_minimum G ht hr hD p a
  · exact ⟨Equiv.refl _, (every_hub_beats_nonhub G ht hr hD (Equiv.refl _) p hp a).le⟩

lemma bad_term_le {t r : ℕ} (G : Graph t r) (p : Guide t r)
    (b : Fin t) (i j : Fin r) :
    (if i = j then 0 else missing G (p (some (b, i))) (p (some (b, j)))) ≤ badCount G p := by
  let f (b : Fin t) (i j : Fin r) : ℤ :=
    if i = j then 0 else missing G (p (some (b, i))) (p (some (b, j)))
  have hterm (b : Fin t) (i j : Fin r) : 0 ≤ f b i j := by
    dsimp [f]
    split_ifs
    · exact le_rfl
    · exact missing_nonneg G _ _
  have hrow (b : Fin t) (i : Fin r) : 0 ≤ ∑ j : Fin r, f b i j :=
    sum_nonneg (fun j _ => hterm b i j)
  have hblock (b : Fin t) : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, f b i j :=
    sum_nonneg (fun i _ => hrow b i)
  calc
    _ ≤ ∑ j : Fin r, f b i j := single_le_sum (fun j _ => hterm b i j) (mem_univ j)
    _ ≤ ∑ i : Fin r, ∑ j : Fin r, f b i j :=
      single_le_sum (fun i _ => hrow b i) (mem_univ i)
    _ ≤ ∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r, f b i j :=
      single_le_sum (fun b _ => hblock b) (mem_univ b)
    _ = _ := rfl

theorem zero_bad_iff_clique_partition {t r : ℕ} (G : Graph t r)
    (s : Equiv.Perm (Vertex t r)) :
    badCount G (hubGuide s) = 0 ↔ IsCliquePartition G s := by
  constructor
  · intro hzero b i j hij
    have hterm := bad_term_le G (hubGuide s) b i j
    rw [hzero, ite_eq_right hij] at hterm
    have hxy : s (b, i) ≠ s (b, j) := by
      intro h
      exact hij (congrArg Prod.snd (s.injective h))
    cases hAdj : G.adj (s (b, i)) (s (b, j)) with
    | true => rfl
    | false =>
      have hbad : missing G ((hubGuide s) (some (b, i))) ((hubGuide s) (some (b, j))) = 1 := by
        simp [hubGuide, missing, hxy, hAdj]
      rw [hbad] at hterm
      omega
  · intro hclique
    unfold badCount withinSum
    apply sum_eq_zero
    intro b _
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp [hubGuide, missing, hij, hclique b i j hij]

end StarGuide
