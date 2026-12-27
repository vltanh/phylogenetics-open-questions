module

public import BionjCherryGls.Defs

@[expose] public section

open scoped BigOperators

namespace BionjCherryGlsChallenge

private theorem outside_injective {E : Type} : Function.Injective (@CherryEdge.outside E) := by
  intro e f h
  simpa using h

private theorem outside_inter {E : Type} [DecidableEq E] (s t : Finset E) :
    s.image CherryEdge.outside ∩ t.image CherryEdge.outside =
      (s ∩ t).image CherryEdge.outside :=
  (Finset.image_inter s t outside_injective).symm

private theorem prod_outside {E : Type} [DecidableEq E] (s : Finset E)
    (qLeft qRight : ℝ) (rho : E → ℝ) :
    (∏ e ∈ s.image CherryEdge.outside, cherryRho qLeft qRight rho e) = ∏ e ∈ s, rho e := by
  rw [Finset.prod_image (fun _ _ _ _ h => outside_injective h)]
  rfl

private theorem insert_same_inter {E : Type} [DecidableEq E]
    (a : E) (s t : Finset E) :
    insert a s ∩ insert a t = insert a (s ∩ t) := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_insert]
  by_cases h : e = a <;> simp [h]

private theorem cherry_left_not_image {E : Type} [DecidableEq E] (s : Finset E) :
    CherryEdge.left ∉ s.image CherryEdge.outside := by simp

private theorem cherry_right_not_image {E : Type} [DecidableEq E] (s : Finset E) :
    CherryEdge.right ∉ s.image CherryEdge.outside := by simp

private theorem point_pair {P : Type} [Fintype P] [DecidableEq P] (C : Matrix P P ℝ)
    (p q : P) : bilinear C (pointWeights p) (pointWeights q) = C p q := by
  simp [bilinear, pointWeights, ite_mul, mul_ite]

private theorem left_sub {P : Type} [Fintype P] (C : Matrix P P ℝ) (u v w : P → ℝ) :
    bilinear C (u - v) w = bilinear C u w - bilinear C v w := by
  simp [bilinear, sub_mul, Finset.sum_sub_distrib]

private theorem right_sub {P : Type} [Fintype P] (C : Matrix P P ℝ) (u v w : P → ℝ) :
    bilinear C u (v - w) = bilinear C u v - bilinear C u w := by
  simp [bilinear, mul_sub, Finset.sum_sub_distrib]

private theorem left_mix {K P : Type} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] (C : Matrix (CherryPair K P) (CherryPair K P) ℝ)
    (a : ℝ) (k : K) (u : CherryPair K P → ℝ) :
    bilinear C (mergedWeights a k) u = a * bilinear C (pointWeights (.onLeft k)) u +
      (1 - a) * bilinear C (pointWeights (.onRight k)) u := by
  simp only [bilinear, mergedWeights, add_mul, Finset.sum_add_distrib, ← mul_assoc,
    Finset.mul_sum]

private theorem right_mix {K P : Type} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] (C : Matrix (CherryPair K P) (CherryPair K P) ℝ)
    (a : ℝ) (k : K) (u : CherryPair K P → ℝ) :
    bilinear C u (mergedWeights a k) = a * bilinear C u (pointWeights (.onLeft k)) +
      (1 - a) * bilinear C u (pointWeights (.onRight k)) := by
  simp only [bilinear, mergedWeights, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;>
    apply Finset.sum_congr rfl <;> intro q _ <;> ring

section
variable {K P E : Type} [DecidableEq E]
  (toward : K → Finset E) (remote : P → Finset E) (rho : E → ℝ) (qLeft qRight : ℝ)

local notation "Cov" => overlap (cherryPath toward remote) (cherryRho qLeft qRight rho)

private theorem cov_ll (k l : K) :
    Cov (.onLeft k) (.onLeft l) = (1 + qLeft) * rootCovariance toward rho k l - 1 := by
  simp only [overlap, cherryPath, insert_same_inter,
    outside_inter, Finset.prod_insert (cherry_left_not_image _), rootCovariance]
  rw [prod_outside]
  rfl

private theorem cov_rr (k l : K) :
    Cov (.onRight k) (.onRight l) = (1 + qRight) * rootCovariance toward rho k l - 1 := by
  simp only [overlap, cherryPath, insert_same_inter,
    outside_inter, Finset.prod_insert (cherry_right_not_image _), rootCovariance]
  rw [prod_outside]
  rfl

private theorem cov_lr (k l : K) :
    Cov (.onLeft k) (.onRight l) = rootCovariance toward rho k l - 1 := by
  have hl : CherryEdge.left ∉ insert CherryEdge.right ((toward l).image CherryEdge.outside) := by simp
  simp only [overlap, cherryPath, Finset.insert_inter_of_notMem hl,
    Finset.inter_insert_of_notMem (cherry_right_not_image _), outside_inter, prod_outside,
    rootCovariance]

private theorem cov_rl (k l : K) :
    Cov (.onRight k) (.onLeft l) = rootCovariance toward rho k l - 1 := by
  have hr : CherryEdge.right ∉ insert CherryEdge.left ((toward l).image CherryEdge.outside) := by simp
  simp only [overlap, cherryPath, Finset.insert_inter_of_notMem hr,
    Finset.inter_insert_of_notMem (cherry_left_not_image _), outside_inter, prod_outside,
    rootCovariance]

private theorem cov_ss :
    Cov .between .between = qLeft + qRight + qLeft * qRight := by
  simp [overlap, cherryPath, Finset.prod_insert, cherryRho]
  ring

private theorem cov_sl (k : K) : Cov .between (.onLeft k) = qLeft := by
  have hi : ({CherryEdge.left, CherryEdge.right} : Finset (CherryEdge E)) ∩
      insert CherryEdge.left ((toward k).image CherryEdge.outside) = {CherryEdge.left} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hl | hr, _ | hout⟩
      · exact hl
      · exact hl
      · cases hr.symm.trans ‹e = CherryEdge.left›
      · subst e
        exact (cherry_right_not_image _ hout).elim
    · intro h
      simp [h]
  simp [overlap, cherryPath, hi, cherryRho]

private theorem cov_sr (k : K) : Cov .between (.onRight k) = qRight := by
  have hi : ({CherryEdge.left, CherryEdge.right} : Finset (CherryEdge E)) ∩
      insert CherryEdge.right ((toward k).image CherryEdge.outside) = {CherryEdge.right} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hl | hr, hright | hout⟩
      · cases hl.symm.trans hright
      · subst e
        exact (cherry_left_not_image _ hout).elim
      · exact hr
      · exact hr
    · intro h
      simp [h]
  simp [overlap, cherryPath, hi, cherryRho]

end

theorem cherry_contrast_and_sum_covariances {K P E : Type} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] [DecidableEq E]
    (toward : K → Finset E) (remote : P → Finset E) (rho : E → ℝ)
    (qLeft qRight : ℝ) (denom : qLeft + qRight ≠ 0) (k l : K) :
    let C := overlap (cherryPath toward remote) (cherryRho qLeft qRight rho)
    let a := mix qLeft qRight
    bilinear C (contrastWeights k) (contrastWeights l) =
      (qLeft + qRight) * rootCovariance toward rho k l ∧
    bilinear C pairSumWeights pairSumWeights = qLeft + qRight + qLeft * qRight ∧
    bilinear C pairSumWeights (contrastWeights k) = qLeft - qRight ∧
    bilinear C pairSumWeights (mergedWeights a l) = 2 * addedVariance qLeft qRight ∧
    bilinear C (contrastWeights k) (mergedWeights a l) = 0 := by
  simp only [contrastWeights, pairSumWeights, left_sub, right_sub, right_mix, point_pair,
    cov_ll, cov_rr, cov_lr, cov_rl, cov_ss, cov_sl, cov_sr, true_and]
  refine ⟨?_, ?_, ?_⟩
  · ring
  all_goals simp only [mix, addedVariance]
  all_goals field_simp [denom]; ring

section
variable {K P E : Type} [DecidableEq E]
  (toward : K → Finset E) (remote : P → Finset E) (rho : E → ℝ) (qLeft qRight : ℝ)

local notation "Cov" => overlap (cherryPath toward remote) (cherryRho qLeft qRight rho)
local notation "PathCov" => overlap (Sum.elim toward remote) rho

private theorem cov_lo (k : K) (p : P) :
    Cov (.onLeft k) (.outside p) = PathCov (.inl k) (.inr p) := by
  simp only [overlap, cherryPath, Finset.insert_inter_of_notMem (cherry_left_not_image _),
    outside_inter, prod_outside, Sum.elim_inl, Sum.elim_inr]

private theorem cov_ro (k : K) (p : P) :
    Cov (.onRight k) (.outside p) = PathCov (.inl k) (.inr p) := by
  simp only [overlap, cherryPath, Finset.insert_inter_of_notMem (cherry_right_not_image _),
    outside_inter, prod_outside, Sum.elim_inl, Sum.elim_inr]

private theorem cov_ol (p : P) (k : K) :
    Cov (.outside p) (.onLeft k) = PathCov (.inr p) (.inl k) := by
  simp only [overlap, cherryPath, Finset.inter_insert_of_notMem (cherry_left_not_image _),
    outside_inter, prod_outside, Sum.elim_inl, Sum.elim_inr]

private theorem cov_or (p : P) (k : K) :
    Cov (.outside p) (.onRight k) = PathCov (.inr p) (.inl k) := by
  simp only [overlap, cherryPath, Finset.inter_insert_of_notMem (cherry_right_not_image _),
    outside_inter, prod_outside, Sum.elim_inl, Sum.elim_inr]

private theorem cov_oo (p q : P) :
    Cov (.outside p) (.outside q) = PathCov (.inr p) (.inr q) := by
  simp only [overlap, cherryPath, outside_inter, prod_outside, Sum.elim_inr]

end

private theorem prod_update_away {E : Type} [DecidableEq E] (s : Finset E) (rho : E → ℝ)
    (stem : E) (scale : ℝ) (h : stem ∉ s) :
    (∏ e ∈ s, if e = stem then rho e * scale else rho e) = ∏ e ∈ s, rho e := by
  apply Finset.prod_congr rfl
  intro e he
  have hne : e ≠ stem := fun heq => h (heq ▸ he)
  simp [hne]

private theorem prod_update_at {E : Type} [DecidableEq E] (s : Finset E) (rho : E → ℝ)
    (stem : E) (scale : ℝ) (h : stem ∈ s) :
    (∏ e ∈ s, if e = stem then rho e * scale else rho e) = (∏ e ∈ s, rho e) * scale := by
  rw [← Finset.prod_erase_mul s (fun e => if e = stem then rho e * scale else rho e) h,
    prod_update_away _ _ _ _ (Finset.notMem_erase _ _), if_pos rfl,
    ← Finset.prod_erase_mul s rho h, mul_assoc]

theorem reduced_distances_keep_overlap_model {K P E : Type} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] [DecidableEq E]
    (toward : K → Finset E) (remote : P → Finset E) (rho : E → ℝ) (stem : E)
    (qLeft qRight : ℝ) (denom : qLeft + qRight ≠ 0)
    (common : ∀ k, stem ∈ toward k) (excluded : ∀ p, stem ∉ remote p)
    (a b : K ⊕ P) :
    let C := overlap (cherryPath toward remote) (cherryRho qLeft qRight rho)
    let mixed := mix qLeft qRight
    let transform : K ⊕ P → CherryPair K P → ℝ := fun p =>
      p.elim (mergedWeights mixed) (fun q => pointWeights (.outside q))
    let newRho := fun e => if e = stem then rho e * (1 + addedVariance qLeft qRight) else rho e
    bilinear C (transform a) (transform b) =
      overlap (Sum.elim toward remote) newRho a b ∧
    (∀ k, bilinear C (contrastWeights k) (transform a) = 0) := by
  constructor
  · cases a with
    | inl k =>
      cases b with
      | inl l =>
        simp only [Sum.elim_inl, left_mix, right_mix, point_pair, cov_ll, cov_rr, cov_lr,
          cov_rl]
        rw [overlap, Sum.elim_inl, Sum.elim_inl,
          prod_update_at _ _ _ _ (Finset.mem_inter.mpr ⟨common k, common l⟩)]
        change _ = rootCovariance toward rho k l * (1 + addedVariance qLeft qRight) - 1
        simp only [mix, addedVariance]
        field_simp [denom]
        ring
      | inr p =>
        simp only [Sum.elim_inl, Sum.elim_inr, left_mix, point_pair, cov_lo, cov_ro]
        simp only [overlap, Sum.elim_inl, Sum.elim_inr]
        rw [prod_update_away _ _ _ _ (fun h => excluded p (Finset.mem_inter.mp h).2)]
        ring
    | inr p =>
      cases b with
      | inl k =>
        simp only [Sum.elim_inl, Sum.elim_inr, right_mix, point_pair, cov_ol, cov_or]
        simp only [overlap, Sum.elim_inl, Sum.elim_inr]
        rw [prod_update_away _ _ _ _ (fun h => excluded p (Finset.mem_inter.mp h).1)]
        ring
      | inr q =>
        simp only [Sum.elim_inr, point_pair, cov_oo]
        simp only [overlap, Sum.elim_inl, Sum.elim_inr]
        rw [prod_update_away _ _ _ _ (fun h => excluded p (Finset.mem_inter.mp h).1)]
  · intro k
    cases a with
    | inl l =>
      exact (cherry_contrast_and_sum_covariances toward remote rho qLeft qRight denom k l).2.2.2.2
    | inr p =>
      simp only [Sum.elim_inr, contrastWeights, left_sub, point_pair, cov_lo, cov_ro, sub_self]

end BionjCherryGlsChallenge
