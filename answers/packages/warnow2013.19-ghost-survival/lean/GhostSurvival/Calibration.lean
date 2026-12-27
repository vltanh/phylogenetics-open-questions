module
public import GhostSurvival.Model

@[expose] public noncomputable section
namespace GhostSurvivalProof
open GhostSurvival Finset

open Filter Topology
section
variable {X : Type} {m : ℕ}

lemma empirical_range (times : Pair X → Fin m → ℝ) : boundedSurvival (dateSurvival times) := by
  intro p t
  constructor
  · unfold dateSurvival; positivity
  · have pos : 0 ≤ (m:ℝ) := by positivity
    rcases pos.eq_or_lt with a|a
    · simp [dateSurvival,← a]
    apply (div_le_one a).mpr
    exact_mod_cast (show (univ.filter fun i => t < times p i).card ≤ m by
      simpa using card_le_card (filter_subset (fun i => t < times p i) univ))

private lemma shifted (dates reported : Pair X → Fin m → ℝ) (p : Pair X) (t h : ℝ)
    (u : ℕ) (bound : outlierCount dates reported h p ≤ u) :
    dateSurvival dates p (t+h) ≤ dateSurvival reported p t + (u:ℝ)/m := by
  let A := univ.filter (fun i => t+h < dates p i)
  let B := univ.filter (fun i => t < reported p i)
  let O := univ.filter (fun i => h < |reported p i - dates p i|)
  have sub : A ⊆ B ∪ O := by
    intro i hi
    by_cases hit : t < reported p i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hit⟩)
    have := (mem_filter.mp hi).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
      linarith [neg_le_abs (reported p i - dates p i)]⟩)
  have cnt : A.card ≤ B.card + u :=
    (card_le_card sub).trans ((card_union_le B O).trans (Nat.add_le_add_left bound _))
  change (A.card:ℝ) / m ≤ (B.card:ℝ) / m + _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)

lemma test_side (truth estimate : Pair X → ℝ → ℝ) (e : ℝ) (p q : Pair X) (s t : ℝ)
    (truthRange : boundedSurvival truth) (estimateRange : boundedSurvival estimate)
    (uniformError : ∀ r v, |estimate r v - truth r v| ≤ e) :
    |estimate p s * estimate q t - truth p s * truth q t| ≤ e + e := by
  have a : |(estimate p s - truth p s) * estimate q t| ≤ e := by
    rw [abs_mul,abs_of_nonneg (estimateRange q t).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (estimateRange q t).2).trans (uniformError _ _)
  have b : |truth p s * (estimate q t - truth q t)| ≤ e := by
    rw [abs_mul,abs_of_nonneg (truthRange p s).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (truthRange p s).2).trans (uniformError _ _)
  rw [show estimate p s * estimate q t - truth p s * truth q t =
    (estimate p s - truth p s)*estimate q t + truth p s*(estimate q t - truth q t) by ring]
  exact (abs_add_le _ _).trans (add_le_add a b)
end

theorem shift_calibration {X : Type} {m : ℕ}
    (dates reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ)
    (delta cap h : ℝ) (u : ℕ)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (modulus : ∀ p t, |truth p (t+h) - truth p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - truth p t| ≤ delta) :
    ∀ p t, |dateSurvival reported p t - truth p t| ≤ errorAllowance delta cap h u m := by
  intro p t
  have rev : outlierCount reported dates h p ≤ u := by
    unfold outlierCount
    simpa only [outlierCount,abs_sub_comm (dates p _) (reported p _)] using bound p
  have lo := shifted dates reported p t h u (bound p)
  have hi := shifted reported dates p (t-h) h u rev
  have up := modulus p (t-h)
  rw [sub_add_cancel] at hi up
  rw [errorAllowance,abs_le]
  constructor
  · linarith [(abs_le.mp (empirical p (t+h))).1,(abs_le.mp (modulus p t)).1]
  · linarith [(abs_le.mp (empirical p (t-h))).2,(abs_le.mp up).1]

theorem calibrated_empirical_survival {X : Type} {m : ℕ}
    (dates reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ) (_hm : 0 < m)
    (delta cap h : ℝ) (u : ℕ) (nonnegative : 0 ≤ h)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (lip : ∀ p s t, |truth p s - truth p t| ≤ cap * |s - t|)
    (empirical : ∀ p t, |dateSurvival dates p t - truth p t| ≤ delta) :
    ∀ p t, |dateSurvival reported p t - truth p t| ≤ errorAllowance delta cap h u m := by
  apply shift_calibration dates reported truth delta cap h u bound _ empirical
  intro p t
  simpa [abs_of_nonneg nonnegative] using lip p (t+h) t

theorem postroot_order_statistic {X : Type} {m : ℕ}
    (reported dates : Pair X → Fin m → ℝ) (p : Pair X)
    (root cutoff error : ℝ) (u : ℕ)
    (rank : RankDate (reported p) u cutoff)
    (calibrated : outlierCount dates reported error p ≤ u)
    (onset : ∀ i, root ≤ dates p i) :
    root ≤ cutoff + error := by
  by_contra! bad
  have sub : (univ.filter fun i => reported p i ≤ cutoff) ⊆
      (univ.filter fun i => error < |reported p i - dates p i|) := by
    intro i hi
    have := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by linarith [onset i,neg_le_abs (reported p i - dates p i)]⟩
  exact Nat.not_succ_le_self u (rank.2.trans ((card_le_card sub).trans calibrated))

theorem determinant_with_estimation_error {X : Type}
    (truth estimate : Pair X → ℝ → ℝ) (e : ℝ) (p q : Pair X) (s t : ℝ)
    (truthRange : boundedSurvival truth) (estimateRange : boundedSurvival estimate)
    (uniformError : ∀ r v, |estimate r v - truth r v| ≤ e) :
    |crossProduct estimate p q s t - crossProduct truth p q s t| ≤ 4 * e := by
  have a := abs_le.mp (test_side truth estimate e p q s t truthRange estimateRange uniformError)
  have b := abs_le.mp (test_side truth estimate e p q t s truthRange estimateRange uniformError)
  unfold GhostSurvival.crossProduct
  rw [abs_le]
  constructor <;> linarith

theorem cutoff_after_root {X : Type} {m : ℕ}
    (dates reported : Pair X → Fin m → ℝ) (root s h : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, root ≤ dates p i) : root ≤ s := by
  obtain ⟨rank,hr,le,_⟩ := clock
  obtain ⟨p,hp⟩ := spans
  exact (postroot_order_statistic reported dates p root _ h u (hr p) (bound p) hp).trans (le p)

theorem cutoff_survival {X : Type} {m : ℕ} (hm : 0 < m)
    (reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ)
    (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (cont : ∀ p, Continuous (truth p))
    (modulus : ∀ p t, |truth p (t+h) - truth p t| ≤ cap*h)
    (uniformError : ∀ p t,
      |dateSurvival reported p t - truth p t| ≤ errorAllowance delta cap h u m) :
    ∃ p, 1 - (errorAllowance delta cap h u m + cap*h + (u:ℝ)/m) ≤ truth p s := by
  obtain ⟨rank,hr,_,p,rfl⟩ := clock
  let e := errorAllowance delta cap h u m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have near : 1 - e - (u:ℝ)/m ≤ truth p (rank p) := by
    apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Iio (rank p))
      (cont p |>.continuousAt (x:=rank p)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    let S := univ.filter fun i => t < reported p i
    have sub : (univ.filter fun i => ¬ t < reported p i) ⊆
        univ.filter fun i => reported p i < rank p := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le_of_not_gt (mem_filter.mp hi).2) ht⟩
    have enough := (card_le_card sub).trans (hr p).1
    have all := card_filter_add_card_filter_not (s:=univ) (fun i => t < reported p i)
    rw [card_univ,Fintype.card_fin] at all
    have sum : m ≤ S.card + u := all.symm.le.trans (Nat.add_le_add_left enough _)
    have a : 1 ≤ dateSurvival reported p t + (u:ℝ)/m := by
      change 1 ≤ (S.card:ℝ)/m + _
      rw [← add_div,le_div_iff₀ hm',one_mul]
      exact_mod_cast sum
    have b : dateSurvival reported p t - truth p t ≤ e := (abs_le.mp (uniformError p t)).2
    linarith
  exact ⟨p,by change 1-(e+cap*h+(u:ℝ)/m) ≤ _; linarith [(abs_le.mp (modulus p (rank p))).1]⟩

end GhostSurvivalProof
