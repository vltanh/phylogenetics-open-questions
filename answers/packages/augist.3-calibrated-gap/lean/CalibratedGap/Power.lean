module

public import CalibratedGap.Singleton
public import CalibratedGap.Concentration

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {L : ℕ}

lemma advBound (j x : Fin 3) : |advantage j x| ≤ 1 := by
  unfold advantage
  split_ifs <;> norm_num

lemma advCounts (w : Fin L → Fin 3) (j : Fin 3) :
    aggregate (fun _ => advantage j) w = (countAt w j : ℝ) - countAt w 0 := by
  simp [aggregate,advantage,sum_sub_distrib,sum_boole,countAt]

lemma advGap (w : Fin L → Fin 3) (j : Fin 3) (hj : j ≠ 0) :
    aggregate (fun _ => advantage j) w ≤ (tripleGap w : ℝ) := by
  rw [advCounts,tripleGap]
  push_cast
  fin_cases j
  · contradiction
  · exact le_max_of_le_right (le_max_left ..)
  · exact le_max_of_le_right (le_max_right ..)

lemma advStar (j : Fin 3) : average (uniform (Fin 3)) (advantage j) = 0 := by
  unfold average
  rw [uniformScale]
  simp [advantage,sum_sub_distrib]

lemma advMean (j : Fin 3) (hj : j ≠ 0) (δ : ℝ) :
    average (species j δ) (fun x => -advantage j x) = -δ := by
  fin_cases j
  · contradiction
  all_goals norm_num [species,average,advantage,Fin.sum_univ_three]

lemma speciesLaw (j : Fin 3) (δ : ℝ) (h : δ ∈ Set.Icc (0:ℝ) 1) : Law (species j δ) := by
  constructor
  · intro x
    unfold species
    split <;> linarith [h.1,h.2]
  · simp [species,sum_add_distrib]; ring

lemma sameUniform : joint (fun _ : Fin L => uniform (Fin 3)) = uniform (Fin L → Fin 3) := by
  ext
  simp [joint,uniform]

/-- `cor:power` The uniform singleton reference has a union bound for its maximal count difference. -/
theorem starGap (a : ℝ) (h : 0 < (L:ℝ) * a) (ha : 0 ≤ a) :
    tail (uniform (Fin L → Fin 3)) (fun w => (tripleGap w : ℝ)) (L*a) ≤
      2 * Real.exp (-(L:ℝ) * a^2 / 2) := by
  let μ := uniform (Fin L → Fin 3)
  let F := fun j : Fin 3 => aggregate (fun _ : Fin L => advantage j)
  have hf (j) : tail μ (F j) (L*a) ≤ Real.exp (-(L:ℝ) * a^2 / 2) := by
    simpa only [μ,F,advStar,sum_const_zero,zero_add,sameUniform] using
      finiteHoeffding (fun _ : Fin L => uniform (Fin 3)) (fun _ => advantage j)
        (fun _ => lawUniform (by simp)) (fun _ => advBound j) a ha
  rw [two_mul]
  apply le_trans _ (add_le_add (hf 1) (hf 2))
  unfold tail
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hn : 0 ≤ μ w := (lawUniform (by simp : 0 < Fintype.card (Fin L → Fin 3))).1 _
  have he : L*a ≤ (tripleGap w : ℝ) → L*a ≤ F 1 w ∨ L*a ≤ F 2 w := by
    simp only [F,advCounts,tripleGap]
    push_cast
    simp only [le_max_iff]
    exact fun e => e.resolve_left h.not_ge
  change (if L*a ≤ (tripleGap w : ℝ) then μ w else 0) ≤ _
  split
  next ht =>
    rcases he ht with h1 | h2
    · rw [ite_eq_left h1]
      split <;> linarith
    · rw [ite_eq_left h2]
      split <;> linarith
  next => split_ifs <;> linarith

/-- `cor:power` An average directional advantage gives exponential power, allowing different reporting strengths across loci. -/
theorem singletonPower (j : Fin 3) (hj : j ≠ 0) (p : Fin L → Fin 3 → ℝ)
    (hp : ∀ i, Law (p i)) (a : ℝ) (ha : 0 ≤ a)
    (h : 0 < L*a) (hm : 2 * (L:ℝ) * a ≤ ∑ i, average (p i) (advantage j)) :
    (∑ w, if 2 * Real.exp (-(L:ℝ) * a^2 / 2) < singletonP w then joint p w else 0) ≤
      Real.exp (-(L:ℝ) * a^2 / 2) := by
  let X := fun _ : Fin L => fun x => -advantage j x
  have hx : ∀ i x, |X i x| ≤ 1 := by simpa only [X,abs_neg] using fun _ : Fin L => advBound j
  apply le_trans _ (finiteHoeffding p X hp hx a ha)
  apply sum_le_sum
  intro w _
  split
  next hw =>
    have he : (tripleGap w : ℝ) < L*a := by
      by_contra! hh
      apply hw.not_ge
      apply le_trans _ (starGap a h ha)
      unfold singletonP tail
      apply sum_le_sum
      intro v _
      split
      next hv => rw [ite_eq_left (hh.trans hv)]
      next => split <;> first | exact le_rfl | exact (lawUniform (by simp : 0 < Fintype.card (Fin L → Fin 3))).1 _
    have hm' (i) : average (p i) (X i) = -average (p i) (advantage j) := by
      simp [average,X]
    have ht : (∑ i, average (p i) (X i)) + L*a ≤ aggregate X w := by
      have hc : aggregate X w = -aggregate (fun _ => advantage j) w := by simp [aggregate,X]
      simp only [hc,hm',sum_neg_distrib]
      linarith [advGap w j hj]
    rw [ite_eq_left ht]
  next => split <;> first | exact le_rfl | exact (jointLaw p hp).1 w

/-- `cor:power` For an exact singleton at each locus the common MSC advantage gives the exponent L times delta squared over eight. -/
theorem speciesPower (hL : 0 < L) (j : Fin 3) (hj : j ≠ 0) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) :
    (∑ w : Fin L → Fin 3, if 2 * Real.exp (-(L:ℝ) * δ^2 / 8) < singletonP w then
       joint (fun _ => species j δ) w else 0) ≤ Real.exp (-(L:ℝ) * δ^2 / 8) := by
  have hp := speciesLaw j δ ⟨hδ.1.le,hδ.2⟩
  have he : average (species j δ) (advantage j) = δ := by
    simpa [average] using advMean j hj δ
  have hd := hδ.1
  have hm : 2 * (L:ℝ) * (δ/2) ≤ ∑ _ : Fin L, average (species j δ) (advantage j) := by
    simp [he]; linarith
  have e : -(L:ℝ) * (δ/2)^2 / 2 = -(L:ℝ) * δ^2 / 8 := by ring
  simpa only [e] using singletonPower j hj (fun _ : Fin L => species j δ)
    (fun _ => hp) (δ/2) (by positivity) (by positivity) hm

end CalibratedGap
