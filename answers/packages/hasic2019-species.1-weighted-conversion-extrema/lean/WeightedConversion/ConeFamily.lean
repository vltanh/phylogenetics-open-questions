import WeightedConversion.ConeFinite

/-! Unordered observed-tree versions of the retained exact doubled-family
results. These compare directly against the same GeneralCosts domain as the
universal cone theorem; no history-reorientation premise is assumed. -/

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

theorem Iso.copies_eq {A B : Tree α} (h : Iso A B) (a : α) :
    Tree.copies a A = Tree.copies a B := by
  induction h with
  | leaf b => rfl
  | fork hA hB ihA ihB => simp [Tree.copies,ihA,ihB]
  | crossed hA hB ihA ihB => simp [Tree.copies,ihA,ihB,Nat.add_comm]

theorem optionIso_copies (a : α) {P Q : Option (Tree α)} (h : OptionIso P Q) :
    optionCopies a P = optionCopies a Q := by
  cases P <;> cases Q <;> simp_all [OptionIso,optionCopies]
  exact Iso.copies_eq h a

theorem doubled_duplication_bound_iso {S : Tree α} (R : History S) (hS : S.unique)
    (hp : OptionIso R.project (some S.doubled)) : S.size ≤ R.D := by
  have h := forced_cherries R hS
  have he : optionCherries R.project = S.size :=
    (optionIso_cherries hp).trans (by simp only [optionCherries, cherries_doubled])
  simpa only [he] using h

theorem doubled_root_cherry_zero (A B : Tree α) :
    Tree.cherry A.doubled B.doubled = 0 := by
  cases A <;> rfl

theorem cherries_merge_doubled_fork_iso (A B : Tree α) (P Q : Option (Tree α))
    (h : OptionIso (merge P Q) (some (Tree.doubled (.fork A B)))) :
    optionCherries (merge P Q) = optionCherries P + optionCherries Q := by
  cases P with
  | none => simp [merge,optionCherries]
  | some X =>
    cases Q with
    | none => simp [merge,optionCherries]
    | some Y =>
      have hi : Iso (.fork X Y) (.fork A.doubled B.doubled) := h
      have hz : Tree.cherry X Y = 0 := by
        cases hi with
        | fork hx hy =>
          exact (cherry_iso hx hy).trans (doubled_root_cherry_zero A B)
        | crossed hx hy =>
          exact (cherry_iso hx hy).trans (doubled_root_cherry_zero B A)
      simp [merge,optionCherries,Tree.cherries,hz]

/-- Rigidity at the mandatory duplication count, with no order fixed on the
observed gene-tree daughters. -/
theorem minimum_duplications_no_losses_iso (S : Tree α) (hS : S.unique)
    (R : History S) (hp : OptionIso R.project (some S.doubled)) (hD : R.D = S.size) :
    R.L = 0 := by
  induction S with
  | leaf a =>
    have hsize := optionIso_size hp
    cases R with
    | loss S => simp [History.project,OptionIso] at hp
    | tip a => simp [History.project,observedSize,Tree.doubled,Tree.size] at hsize
    | dup R Q =>
      have h0 : R.D = 0 ∧ Q.D = 0 := by
        simp only [History.D,History.dups,Multiset.card_add,
          Multiset.card_singleton,Tree.size] at hD
        unfold History.D
        omega
      rcases leaf_zero_dup R h0.1 with rfl | rfl <;>
        rcases leaf_zero_dup Q h0.2 with rfl | rfl
      all_goals simp [History.project,merge,observedSize,Tree.doubled,Tree.size,
        History.L,History.losses] at *
  | fork A B ihA ihB =>
    rcases hS with ⟨hA,hB,hd⟩
    cases R with
    | loss S => simp [History.project,OptionIso] at hp
    | dup R Q =>
      have h1 := forced_cherries R ⟨hA,hB,hd⟩
      have h2 := forced_cherries Q ⟨hA,hB,hd⟩
      have he := cherries_merge_doubled_fork_iso A B R.project Q.project hp
      have hc : optionCherries (merge R.project Q.project) = A.size+B.size := by
        simpa only [History.project,optionCherries,cherries_doubled,Tree.size] using
          optionIso_cherries hp
      simp only [History.D,History.dups,Multiset.card_add,
        Multiset.card_singleton,Tree.size] at hD h1 h2
      omega
    | split R Q =>
      have hs := split_doubled_iso R Q hd hp
      have h1 := doubled_duplication_bound_iso R hA hs.1
      have h2 := doubled_duplication_bound_iso Q hB hs.2
      have heq : R.D = A.size ∧ Q.D = B.size := by
        simp only [History.D,History.dups,Multiset.card_add,Tree.size] at hD h1 h2
        unfold History.D
        omega
      have hl1 := ihA hA R hs.1 heq.1
      have hl2 := ihB hB Q hs.2 heq.2
      simp only [History.L,History.losses,Multiset.card_add] at *
      omega

/-- Copy conservation and same-cell matching force an unpaired duplication,
independently of the chosen unordered projection isomorphism. -/
theorem unpaired_duplication_iso {S : Tree α} (hS : S.unique)
    (R : History S) (hp : OptionIso R.project (some S.doubled)) (P : Pairing R) :
    1 ≤ R.D - P.C := by
  obtain ⟨a,ha⟩ := labels_nonempty S
  have hc := copy_conservation R hS a
  have hcopies : optionCopies a R.project = 2 := by
    rw [optionIso_copies a hp]
    simp only [optionCopies,copies_doubled,copies_unique S hS,if_pos ha]
  have hd : along a R.dups = along a R.losses + 1 := by
    rw [hcopies,if_pos ha] at hc
    omega
  have hcl : along a P.converted ≤ along a R.losses :=
    Multiset.card_le_card (Multiset.filter_le_filter _ P.le_losses)
  have hcd : P.converted.filter (fun U => a ∈ U.labels) ≤
      R.dups.filter (fun U => a ∈ U.labels) :=
    Multiset.filter_le_filter _ P.le_dups
  have hpath : along a (R.dups-P.converted) =
      along a R.dups-along a P.converted := by
    unfold along
    rw [Multiset.filter_sub,Multiset.card_sub hcd]
  have hle : along a (R.dups-P.converted) ≤ (R.dups-P.converted).card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  rw [Multiset.card_sub P.le_dups] at hle
  change along a (R.dups-P.converted) ≤ R.D-P.C at hle
  omega

theorem optimal_lower_bound_iso (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (R : History S) (hp : OptionIso R.project (some S.doubled)) (P : Pairing R) :
    min (S.size * d) (d + S.size * c) ≤ P.cost d l c := by
  have hD := doubled_duplication_bound_iso R hS hp
  have hB := pairing_card_bounds P
  have hU := unpaired_duplication_iso hS R hp P
  by_cases he : R.D = S.size
  · have hL := minimum_duplications_no_losses_iso S hS R hp he
    have hC : P.C = 0 := by omega
    have hcost : P.cost d l c = S.size * d := by
      simp [Pairing.cost, hL, hC, he, mul_comm]
    rw [hcost]
    exact min_le_left _ _
  · have hD' : S.size + 1 ≤ R.D := by omega
    have hsumNat : R.D - P.C + P.C = R.D := Nat.sub_add_cancel hB.1
    have hsum : ((R.D - P.C : ℕ) : ℝ) + P.C = R.D := by exact_mod_cast hsumNat
    have hUr : (1 : ℝ) ≤ (R.D - P.C : ℕ) := by exact_mod_cast hU
    have hDr : (S.size : ℝ) + 1 ≤ R.D := by exact_mod_cast hD'
    have hLn : (0 : ℝ) ≤ (R.L - P.C : ℕ) := Nat.cast_nonneg _
    have hCn : (0 : ℝ) ≤ P.C := Nat.cast_nonneg _
    have hUn : (0 : ℝ) ≤ (R.D - P.C : ℕ) := Nat.cast_nonneg _
    have hlterm := mul_nonneg hl hLn
    rcases le_total c d with hcd | hdc
    · have hprod := mul_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr hUr)
      have hm := mul_nonneg hc (sub_nonneg.mpr hDr)
      apply le_trans (min_le_right _ _)
      unfold Pairing.cost
      nlinarith
    · have hprod := mul_nonneg (sub_nonneg.mpr hdc) hCn
      have hm := mul_nonneg hd (sub_nonneg.mpr (le_trans (by linarith :
        (S.size : ℝ) ≤ S.size + 1) hDr))
      apply le_trans (min_le_left _ _)
      unfold Pairing.cost
      nlinarith

/-- The exact doubled-family optimum in the same unordered all-history
cost domain used by the general cone theorem. -/
theorem exact_optimum_unordered (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    IsLeast (GeneralCosts S S.doubled d l c)
      (min (S.size*d) (d+S.size*c)) := by
  constructor
  · by_cases h : S.size*d ≤ d+S.size*c
    · rw [min_eq_left h]
      refine ⟨History.baseline S,?_,Pairing.none _,(baseline_cost S d l c).symm⟩
      simpa only [baseline_project] using optionIso_refl (some S.doubled)
    · rw [min_eq_right (le_of_not_ge h)]
      refine ⟨History.reserve S,?_,reservePairing S,(reserve_cost S d l c).symm⟩
      simpa only [reserve_project] using optionIso_refl (some S.doubled)
  · rintro v ⟨R,hp,P,rfl⟩
    exact optimal_lower_bound_iso S hS d l c hd hl hc R hp P

/-- Every positive discount for conversion defeats LCA completion on some
finite instance, however small the discount and whatever the loss cost. -/
theorem every_discount_fails_unordered (d l c : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hl : 0 ≤ l) :
    ∃ k : ℕ,
      IsLeast (GeneralCosts (comb k) (comb k).doubled d l c)
        (min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c)) ∧
      min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c) < (k + 1 : ℕ) * d := by
  have hgap : 0 < d - c := sub_pos.mpr hcd
  obtain ⟨k, hk⟩ := exists_nat_gt (d / (d - c))
  have hkgap : d < (k : ℝ) * (d - c) := (div_lt_iff₀ hgap).mp hk
  refine ⟨k, ?_, ?_⟩
  · simpa only [comb_size] using
      exact_optimum_unordered (comb k) (comb_unique k) d l c (le_trans hc (le_of_lt hcd)) hl hc
  · have h : d < ((comb k).size : ℝ) * (d - c) := by
      simp only [comb_size, Nat.cast_add, Nat.cast_one]
      nlinarith
    simpa only [comb_size] using (strict_improvement_iff (comb k) d c).2 h

/-- All three costs are strictly positive in this unbounded-gap family.
The LCA cost is `2k+3`; the exact optimum is `2`. -/
theorem positive_unbounded_gap_unordered (k : ℕ) :
    let m : ℕ := 2 * k + 3
    let c : ℝ := 1 / m
    0 < c ∧ IsLeast (GeneralCosts (comb (2 * k + 2)) (comb (2 * k + 2)).doubled 1 1 c) 2 ∧
      (k : ℝ) * 2 < (Pairing.none (History.baseline (comb (2 * k + 2)))).cost 1 1 c := by
  dsimp only
  have hm : (0 : ℝ) < (2 * k + 3 : ℕ) := by positivity
  have hm2 : (2 : ℝ) ≤ (2 * k + 3 : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k + 3)
  have hc : (0 : ℝ) < 1 / (2 * k + 3 : ℕ) := one_div_pos.mpr hm
  have hmul : ((2 * k + 3 : ℕ) : ℝ) * (1 / (2 * k + 3 : ℕ)) = 1 := by
    field_simp [ne_of_gt hm]
  refine ⟨hc, ?_, ?_⟩
  · have h := exact_optimum_unordered (comb (2 * k + 2)) (comb_unique _) 1 1
      (1 / (2 * k + 3 : ℕ)) (by norm_num) (by norm_num) (le_of_lt hc)
    have hs : (comb (2 * k + 2)).size = 2 * k + 3 := by simp
    simpa only [hs, mul_one, hmul, one_add_one_eq_two, min_eq_right hm2] using h
  · rw [baseline_cost, comb_size]
    push_cast
    nlinarith

/-- Fixed zero conversion cost already makes the LCA/optimum ratio equal to
the number of taxa, for every binary species-tree shape. -/
theorem zero_conversion_optimum_unordered (S : Tree ℕ) (hS : S.unique) (l : ℝ) (hl : 0 ≤ l) :
    IsLeast (GeneralCosts S S.doubled 1 l 0) 1 := by
  have hn : 1 ≤ S.size := by have := size_pos S; omega
  have hm : (1 : ℝ) ≤ S.size := by exact_mod_cast hn
  have h := exact_optimum_unordered S hS 1 l 0 (by norm_num) hl (by norm_num)
  simpa only [mul_one, mul_zero, add_zero, min_eq_right hm] using h

/-- The labelled caterpillars already witness the necessity of the boundary. -/
theorem uniform_comb_lca_unordered_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ k : ℕ, IsLeast (GeneralCosts (comb k) (comb k).doubled d l c) ((k + 1 : ℕ) * d)) ↔ d ≤ c := by
  constructor
  · intro h
    by_contra hdc
    obtain ⟨k, hmin, hbad⟩ := every_discount_fails_unordered d l c hc (lt_of_not_ge hdc) hl
    have hle := (h k).2 hmin.1
    exact (not_le_of_gt hbad) hle
  · intro hdc k
    have hm : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    have hprod := mul_nonneg hm (sub_nonneg.mpr hdc)
    have hle : ((k + 1 : ℕ) : ℝ) * d ≤ d + (k + 1 : ℕ) * c := by nlinarith
    have h := exact_optimum_unordered (comb k) (comb_unique k) d l c hd hl hc
    simpa only [comb_size, min_eq_left hle] using h

/-- The conversion/duplication boundary is exact for uniform LCA optimality
on all binary species-tree shapes with distinct taxon labels. -/
theorem uniform_lca_unordered_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ S : Tree ℕ, S.unique → IsLeast (GeneralCosts S S.doubled d l c) (S.size * d)) ↔ d ≤ c := by
  constructor
  · intro h
    apply (uniform_comb_lca_unordered_iff d l c hd hl hc).1
    intro k
    simpa only [comb_size] using h (comb k) (comb_unique k)
  · intro hdc S hS
    have hm : (0 : ℝ) ≤ S.size := Nat.cast_nonneg _
    have hprod := mul_nonneg hm (sub_nonneg.mpr hdc)
    have hle : (S.size : ℝ) * d ≤ d + S.size * c := by nlinarith
    simpa only [min_eq_left hle] using exact_optimum_unordered S hS d l c hd hl hc

end Cone
end WeightedConversion
