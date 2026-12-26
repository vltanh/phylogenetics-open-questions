import SparseSPIn.Defs

noncomputable section
open scoped BigOperators

namespace SparseSPIn
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem factor_nonnegative (s : ι → ℕ) (c : Counts s) (i : ι) (j : Fin (s i)) :
    0 ≤ factor s c i j := by
  unfold factor
  positivity

theorem fiber_factor_sum (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (c : Counts s) (i : ι) :
    (∑ j : Fin (s i), factor s c i j) = s i := by
  have hd : (total s c i : ℝ) + s i ≠ 0 := by
    have : (0 : ℝ) < s i := by exact_mod_cast hs i
    positivity
  simp only [factor, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hc : (∑ j : Fin (s i), (c ⟨i, j⟩ : ℝ)) = total s c i := by
    simp [total]
  rw [hc]
  exact mul_div_cancel_right₀ (s i : ℝ) hd

theorem null_transition_total (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (h : List (Observation s)) :
    (∑ i, ∑ _j : Fin (s i), transition s q h i) = 1 := by
  have hi (i : ι) : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
  simp only [transition, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  convert hq h using 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hi i]

theorem null_factor_mean (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (h : List (Observation s)) (c : Counts s) :
    (∑ i, ∑ j : Fin (s i), transition s q h i * factor s c i j) = 1 := by
  simp only [← Finset.mul_sum]
  simp only [fiber_factor_sum s hs]
  convert hq h using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold transition
  have hi : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
  exact div_mul_cancel₀ (q h i) hi

theorem finite_expected_wealth (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) :
    expectedWealth s q t h c w = w := by
  induction t generalizing h c w with
  | zero => rfl
  | succ t ih =>
      simp only [expectedWealth, ih]
      calc
        (∑ i, ∑ j : Fin (s i), transition s q h i * (w * factor s c i j)) =
            w * (∑ i, ∑ j : Fin (s i), transition s q h i * factor s c i j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = w := by rw [null_factor_mean s hs q hq]; ring

theorem finite_crossing_bound (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (hq0 : ∀ h i, 0 ≤ q h i)
    (a : ℝ) (ha : 0 < a) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) (hw : 0 ≤ w) :
    a * crossingProbability s q a t h c w ≤ w := by
  induction t generalizing h c w with
  | zero =>
      simp only [crossingProbability]
      split_ifs with ht
      · simpa using ht
      · simpa using hw
  | succ t ih =>
      simp only [crossingProbability]
      split_ifs with ht
      · simpa using ht
      · calc
          a * (∑ i, ∑ j : Fin (s i), transition s q h i *
              crossingProbability s q a t (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
                (w * factor s c i j)) ≤
              ∑ i, ∑ j : Fin (s i), transition s q h i * (w * factor s c i j) := by
            simp only [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            have hp : 0 ≤ transition s q h i := div_nonneg (hq0 h i) (Nat.cast_nonneg _)
            have hz := ih (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
              (w * factor s c i j) (mul_nonneg hw (factor_nonnegative s c i j))
            nlinarith [mul_le_mul_of_nonneg_left hz hp]
          _ = w := by
            have he := finite_expected_wealth s hs q hq 1 h c w
            simpa only [expectedWealth] using he

theorem fresh_factor (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (c : Counts s) (i : ι) (j : Fin (s i))
    (hfresh : ∀ k : Fin (s i), c ⟨i, k⟩ = 0) : factor s c i j = 1 := by
  have hi : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
  simp [factor, total, hfresh, hi]

theorem singleton_orbit_blindness (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    {N : ℕ} (x : Fin N → Observation s)
    (hdistinct : Function.Injective (fun t => (x t).1)) : pathWealth s x = 1 := by
  unfold pathWealth
  apply Finset.prod_eq_one
  intro t _
  apply fresh_factor s hs
  intro j
  unfold pastCounts
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hkt, hx⟩ := (Finset.mem_filter.mp hk).2
  have hc := congrArg (fun z : Observation s => z.1) hx
  have he : k = t := hdistinct hc
  subst k
  exact (lt_irrefl t.val) hkt

theorem fiber_evidence_zero (s : ℕ) (hs : 0 < s) : fiberEvidence s (fun _ => 0) = 1 := by
  simp [fiberEvidence, Nat.factorial_ne_zero]

theorem fiber_evidence_update (s : ℕ) (hs : 0 < s)
    (c : Fin s → ℕ) (j : Fin s) :
    fiberEvidence s (Function.update c j (c j + 1)) =
      fiberEvidence s c * ((s : ℝ) * ((c j : ℝ) + 1) / ((∑ k, (c k : ℝ)) + s)) := by
  have hsum : (∑ k, Function.update c j (c j + 1) k) = (∑ k, c k) + 1 := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
    simp only [Finset.sdiff_singleton_eq_erase]
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)]
    omega
  have hprod : (∏ k, (Function.update c j (c j + 1) k).factorial) =
      (c j + 1) * ∏ k, (c k).factorial := by
    have he : (fun k => (Function.update c j (c j + 1) k).factorial) =
        Function.update (fun k => (c k).factorial) j (c j + 1).factorial := by
      funext k
      by_cases hk : k = j <;> simp [hk]
    rw [he, Finset.prod_update_of_mem (Finset.mem_univ j)]
    simp only [Finset.sdiff_singleton_eq_erase]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (c k).factorial)
      (Finset.mem_univ j), Nat.factorial_succ]
    ring
  let N := ∑ k, c k
  have harith : N + 1 + s - 1 = (N + s - 1) + 1 := by omega
  have hsucc : N + s - 1 + 1 = N + s := by omega
  have hden : ((N + s - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (N + s - 1)
  have hNs : (N : ℝ) + s ≠ 0 := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hcast : (∑ k, (c k : ℝ)) = N := by simp [N]
  unfold fiberEvidence
  rw [hsum, hprod]
  change ((s ^ (N + 1) * (s - 1).factorial * ((c j + 1) * ∏ k, (c k).factorial) : ℕ) : ℝ) /
      ((N + 1 + s - 1).factorial : ℝ) = _
  rw [harith, Nat.factorial_succ, hsucc, hcast, pow_succ]
  change _ = ((s ^ N * (s - 1).factorial * ∏ k, (c k).factorial : ℕ) : ℝ) /
    ((N + s - 1).factorial : ℝ) * ((s : ℝ) * ((c j : ℝ) + 1) / ((N : ℝ) + s))
  push_cast
  field_simp [hden, hNs]
  <;> ring

theorem closed_evidence_update (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (c : Counts s) (x : Observation s) :
    closedEvidence s (bump s c x) = closedEvidence s c * factor s c x.1 x.2 := by
  rcases x with ⟨i, j⟩
  have hsame : (fun k => bump s c ⟨i, j⟩ ⟨i, k⟩) =
      Function.update (fun k => c ⟨i, k⟩) j (c ⟨i, j⟩ + 1) := by
    funext k
    by_cases hk : k = j
    · subst k; simp [bump]
    · simp [bump, Function.update_apply, hk]
  have hother (i' : ι) (hi : i' ≠ i) :
      (fun k => bump s c ⟨i, j⟩ ⟨i', k⟩) = (fun k => c ⟨i', k⟩) := by
    funext k
    have hne : (⟨i', k⟩ : Observation s) ≠ ⟨i, j⟩ := by
      intro hh
      exact hi (congrArg Sigma.fst hh)
    simp [bump, Function.update_of_ne hne]
  unfold closedEvidence
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i' => fiberEvidence (s i') (fun k => bump s c ⟨i, j⟩ ⟨i', k⟩))
    (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i' => fiberEvidence (s i') (fun k => c ⟨i', k⟩)) (Finset.mem_univ i)]
  rw [hsame, fiber_evidence_update (s i) (hs i)]
  have hr : (∏ i' ∈ Finset.univ.erase i,
      fiberEvidence (s i') (fun k => bump s c ⟨i, j⟩ ⟨i', k⟩)) =
      ∏ i' ∈ Finset.univ.erase i, fiberEvidence (s i') (fun k => c ⟨i', k⟩) := by
    apply Finset.prod_congr rfl
    intro i' hi
    rw [hother i' (Finset.mem_erase.mp hi).1]
  rw [hr]
  have ht : (∑ k : Fin (s i), (c ⟨i, k⟩ : ℝ)) = total s c i := by simp [total]
  simp only [factor, ht]
  ring

theorem closed_form_from_counts (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (xs : List (Observation s)) (c : Counts s) :
    runWealth s xs c (closedEvidence s c) = closedEvidence s (finalCounts s xs c) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
      simp only [runWealth, finalCounts]
      rw [← closed_evidence_update s hs]
      exact ih _

theorem closed_form_from_empty (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (xs : List (Observation s)) :
    runWealth s xs (fun _ => 0) 1 =
      closedEvidence s (finalCounts s xs (fun _ => 0)) := by
  have hz : closedEvidence s (fun _ => 0) = 1 := by
    unfold closedEvidence
    apply Finset.prod_eq_one
    intro i _
    exact fiber_evidence_zero (s i) (hs i)
  rw [← hz]
  exact closed_form_from_counts s hs xs _

theorem finite_rank_bound {α : Type*} [Fintype α] [DecidableEq α]
    (T : α → ℝ) (k : ℕ) :
    (Finset.univ.filter fun x => upperRank T x ≤ k).card ≤ k := by
  let S := Finset.univ.filter fun x => upperRank T x ≤ k
  change S.card ≤ k
  by_cases he : S = ∅
  · simp [he]
  have hn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image T hn
  have hsub : S ⊆ Finset.univ.filter (fun y => T x ≤ T y) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hmin y hy⟩
  have hcard := Finset.card_le_card hsub
  have hk := (Finset.mem_filter.mp hx).2
  exact le_trans hcard hk

/-! A strictly positive all-order interaction invisible after any deletion. -/

theorem letter_zero_sum {n : ℕ} (i : Fin n) :
    (∑ a : DNA, letterContrast i a) = 0 := by
  unfold letterContrast
  split_ifs <;> norm_num [u, v, Fin.sum_univ_succ]

theorem letter_abs_one {n : ℕ} (i : Fin n) (a : DNA) :
    |letterContrast i a| = 1 := by
  unfold letterContrast u v
  split_ifs <;> norm_num

theorem contrast_abs_one {n : ℕ} (x : Word n) : |wordContrast x| = 1 := by
  simp only [wordContrast, Finset.abs_prod]
  simp [letter_abs_one]

theorem contrast_coordinate_sum {n : ℕ} (x : Word n) (j : Fin n) :
    (∑ a : DNA, wordContrast (Function.update x j a)) = 0 := by
  have hf (a : DNA) : wordContrast (Function.update x j a) =
      letterContrast j a * ∏ i ∈ Finset.univ.erase j, letterContrast i (x i) := by
    unfold wordContrast
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hij]
  simp only [hf, ← Finset.sum_mul, letter_zero_sum, zero_mul]

theorem single_deletion_uniform {n : ℕ} (η : ℝ) (x : Word n) (j : Fin n) :
    (∑ a : DNA, perturbed η (Function.update x j a)) = 4 * uniformMass n := by
  simp only [perturbed, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, contrast_coordinate_sum]
  ring

theorem every_proper_marginal_uniform {n : ℕ} (η : ℝ)
    (J : List (Fin n)) (hJ : J ≠ []) (x : Word n) :
    sumCoordinates (perturbed η) J x = (4 : ℝ) ^ J.length * uniformMass n := by
  revert hJ x
  induction J with
  | nil =>
      intro hJ x
      exact False.elim (hJ rfl)
  | cons j J ih =>
      intro hJ x
      cases J with
      | nil => simpa [sumCoordinates] using single_deletion_uniform η x j
      | cons k K =>
          rw [sumCoordinates]
          have hne : k :: K ≠ [] := List.cons_ne_nil _ _
          simp_rw [ih hne]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, List.length_cons, pow_succ]
          ring

theorem perturbed_positive {n : ℕ} (η : ℝ) (hη : |η| < 1) (x : Word n) :
    0 < perturbed η x := by
  have hb : 0 < uniformMass n := by
    unfold uniformMass
    exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hc := contrast_abs_one x
  have hm : |η * wordContrast x| < 1 := by simpa [abs_mul, hc] using hη
  have hlo := (abs_lt.mp hm).1
  unfold perturbed
  exact mul_pos hb (by linarith)

theorem complement_contrast {n : ℕ} (hn : 0 < n) (x : Word n) :
    wordContrast (complementWord x) = -wordContrast x := by
  let z : Fin n := ⟨0, hn⟩
  have hu (a : DNA) : u (complement a) = -u a := by
    fin_cases a <;> norm_num [u, complement, Fin.rev]
  have hv (a : DNA) : v (complement a) = v a := by
    fin_cases a <;> norm_num [v, complement, Fin.rev]
  unfold wordContrast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => letterContrast i (x i))
    (Finset.mem_univ z)]
  have hzero : letterContrast z (complementWord x z) = -letterContrast z (x z) := by
    simpa [letterContrast, z, complementWord] using hu (x z)
  rw [hzero]
  have hrest : (∏ i ∈ Finset.univ.erase z, letterContrast i (complementWord x i)) =
      ∏ i ∈ Finset.univ.erase z, letterContrast i (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
    have hi0 : i.val ≠ 0 := by
      intro hh
      apply hiz
      exact Fin.ext hh
    simp [letterContrast, hi0, complementWord, hv]
  rw [hrest]
  ring

theorem complement_bijective (n : ℕ) : Function.Bijective (@complementWord n) := by
  apply Function.Involutive.bijective
  intro x
  funext i
  simp [complementWord, complement]

theorem perturbed_not_symmetric {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 < η) (x : Word n) :
    perturbed η (complementWord x) ≠ perturbed η x := by
  have hb : uniformMass n ≠ 0 := by
    unfold uniformMass
    exact one_div_ne_zero (by exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0))
  have hh : wordContrast x ≠ 0 := by
    intro he
    have := contrast_abs_one x
    simp [he] at this
  intro he
  simp only [perturbed, complement_contrast hn] at he
  have hz : uniformMass n * η * wordContrast x = 0 := by nlinarith [he]
  exact (mul_ne_zero (mul_ne_zero hb (ne_of_gt hη)) hh) hz

theorem perturbed_normalized {n : ℕ} (hn : 0 < n) (η : ℝ) :
    (∑ x : Word n, perturbed η x) = 1 := by
  have hc : (∑ x : Word n, wordContrast x) = 0 := by
    have he := (complement_bijective n).sum_comp (@wordContrast n)
    simp_rw [complement_contrast hn] at he
    rw [Finset.sum_neg_distrib] at he
    linarith
  have hcard : (Fintype.card (Word n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0)
  simp only [perturbed, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, hc, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, uniformMass]
  exact one_div_mul_cancel hcard

theorem totalVariation_to_uniform {n : ℕ} (η : ℝ) (hη : 0 ≤ η) :
    totalVariation (perturbed (n := n) η) (fun _ => uniformMass n) = η / 2 := by
  have hb : 0 ≤ uniformMass n := by unfold uniformMass; positivity
  have hx (x : Word n) : |perturbed η x - uniformMass n| = uniformMass n * η := by
    have he : perturbed η x - uniformMass n = uniformMass n * η * wordContrast x := by
      unfold perturbed
      ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hη, contrast_abs_one]
    ring
  have hc : (Fintype.card (Word n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0)
  simp only [totalVariation, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold uniformMass
  field_simp [hc]

theorem symmetry_distance_lower_bound {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 ≤ η) (q : Word n → ℝ)
    (hq : ∀ x, q (complementWord x) = q x) :
    η / 2 ≤ totalVariation (perturbed η) q := by
  have hb : 0 ≤ uniformMass n := by unfold uniformMass; positivity
  have hp (x : Word n) :
      2 * uniformMass n * η ≤
        |perturbed η x - q x| + |perturbed η (complementWord x) - q (complementWord x)| := by
    have hd : |perturbed η x - perturbed η (complementWord x)| = 2 * uniformMass n * η := by
      have he : perturbed η x - perturbed η (complementWord x) =
          2 * uniformMass n * η * wordContrast x := by
        simp only [perturbed, complement_contrast hn]
        ring
      rw [he, abs_mul, abs_of_nonneg (by positivity), contrast_abs_one]
      ring
    rw [← hd, hq]
    convert abs_sub_le (perturbed η x) (q x) (perturbed η (complementWord x)) using 1
    rw [abs_sub_comm (q x)]
  have hsum := Finset.sum_le_sum (fun (x : Word n) (_ : x ∈ Finset.univ) => hp x)
  rw [Finset.sum_add_distrib] at hsum
  have he := (complement_bijective n).sum_comp
    (fun x : Word n => |perturbed η x - q x|)
  rw [he] at hsum
  have hc : (Fintype.card (Word n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0)
  have hl : (∑ _x : Word n, 2 * uniformMass n * η) = 2 * η := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformMass]
    field_simp [hc]
  rw [hl] at hsum
  unfold totalVariation
  linarith

end SparseSPIn
