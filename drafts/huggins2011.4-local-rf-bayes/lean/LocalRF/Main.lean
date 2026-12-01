import LocalRF.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LocalRF

open Finset
open scoped symmDiff

noncomputable section

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

theorem dist_eq_card (T U : Finset F) : dist T U = ((T ∆ U).card : ℝ) := by
  classical
  have h : ∀ s, mismatch T U s = (if s ∈ T ∆ U then 1 else 0 : ℝ) := by
    intro s
    by_cases ht : s ∈ T <;> by_cases hu : s ∈ U <;>
      simp [mismatch, Finset.mem_symmDiff, ht, hu]
  unfold dist
  simp_rw [h]
  simp

theorem uniform_mass (A : Finset I) : mass (fun _ : I => (1 : ℝ)) A = (A.card : ℝ) := by
  classical
  simp [mass, mask]

theorem dist_self (T : Finset F) : dist T T = 0 := by
  classical
  unfold dist
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : s ∈ T <;> simp [mismatch, h]

theorem dist_symm (T U : Finset F) : dist T U = dist U T := by
  classical
  unfold dist
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s ∈ T <;> by_cases k : s ∈ U <;> simp [mismatch, h, k]

theorem dist_nonneg (T U : Finset F) : 0 ≤ dist T U := by
  classical
  apply Finset.sum_nonneg
  intro s _
  by_cases h : s ∈ T <;> by_cases k : s ∈ U <;> simp [mismatch, h, k]

theorem dist_triangle (T U V : Finset F) : dist T V ≤ dist T U + dist U V := by
  classical
  unfold dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : s ∈ T <;> by_cases k : s ∈ U <;> by_cases l : s ∈ V <;>
    norm_num [mismatch, h, k, l]

theorem mask_nonneg (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (A : Finset I) (i : I) :
    0 ≤ mask p A i := by
  by_cases hi : i ∈ A <;> simp [mask, hi, hp i]

theorem mass_univ (p : I → ℝ) : mass p univ = ∑ i, p i := by
  simp [mass, mask]

theorem incompatible_support_le (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (A : Finset I)
    (a b : F) (hne : a ≠ b) (hab : ¬compat a b) :
    support p trees A a + support p trees A b ≤ mass p A := by
  classical
  unfold support mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : a ∈ trees i
  · by_cases hb : b ∈ trees i
    · exact False.elim (hab (ht i a ha b hb hne))
    · simp [ha, hb]
  · by_cases hb : b ∈ trees i
    · simp [ha, hb]
    · simpa [ha, hb] using mask_nonneg p hp A i

/-- Weighted strict-majority splits are compatible, including unresolved inputs. -/
theorem majority_feasible (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (A : Finset I) :
    Feasible compat (majority p trees A) := by
  classical
  intro a ha b hb hne
  have ha' : mass p A < 2 * support p trees A a := (Finset.mem_filter.mp ha).2
  have hb' : mass p A < 2 * support p trees A b := (Finset.mem_filter.mp hb).2
  by_contra hab
  have hsum := incompatible_support_le p trees compat hp ht A a b hne hab
  linarith

theorem linearRisk_eq_coordinates (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    linearRisk p trees A T = ∑ s, coordRisk p trees A T s := by
  classical
  unfold linearRisk dist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ T
  · simp only [coordRisk, hs, if_true]
    unfold mass support
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s ∈ trees i <;> simp [mismatch, hs, hi]
  · simp only [coordRisk, hs, if_false]
    unfold support
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s ∈ trees i <;> simp [mismatch, hs, hi]

theorem coord_lower (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) (s : F) :
    min (support p trees A s) (mass p A - support p trees A s) ≤
      coordRisk p trees A T s := by
  by_cases hs : s ∈ T
  · simpa [coordRisk, hs] using min_le_right (support p trees A s)
      (mass p A - support p trees A s)
  · simpa [coordRisk, hs] using min_le_left (support p trees A s)
      (mass p A - support p trees A s)

theorem medianCost_le (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    medianCost p trees A ≤ linearRisk p trees A T := by
  rw [linearRisk_eq_coordinates]
  exact Finset.sum_le_sum (fun s _ => coord_lower p trees A T s)

theorem coordinate_equality_iff (M s : ℝ) (b : Prop) [Decidable b] :
    (if b then M - s else s) = min s (M - s) ↔
      (if b then M ≤ 2 * s else 2 * s ≤ M) := by
  by_cases hb : b
  · simp only [hb, if_true]
    constructor
    · intro h
      have hle := min_le_left s (M - s)
      rw [← h] at hle
      linarith
    · intro h
      exact (min_eq_right (by linarith)).symm
  · simp only [hb, if_false]
    constructor
    · intro h
      have hle := min_le_right s (M - s)
      rw [← h] at hle
      linarith
    · intro h
      exact (min_eq_left (by linarith)).symm

/-- Equality is featurewise, so all compatible choices at exactly one half are retained. -/
theorem linearRisk_eq_iff (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    linearRisk p trees A T = medianCost p trees A ↔ MedianRule p trees A T := by
  classical
  constructor
  · intro he s
    have hn : ∀ s : F, 0 ≤ coordRisk p trees A T s -
        min (support p trees A s) (mass p A - support p trees A s) :=
      fun s => sub_nonneg.mpr (coord_lower p trees A T s)
    have hz : (∑ s, (coordRisk p trees A T s -
        min (support p trees A s) (mass p A - support p trees A s))) = 0 := by
      rw [Finset.sum_sub_distrib, ← linearRisk_eq_coordinates]
      change linearRisk p trees A T - medianCost p trees A = 0
      rw [he, sub_self]
    have hs := Finset.single_le_sum (s := (univ : Finset F))
      (fun j _ => hn j) (Finset.mem_univ s)
    rw [hz] at hs
    have heq : coordRisk p trees A T s =
        min (support p trees A s) (mass p A - support p trees A s) := by
      linarith [hn s]
    exact (coordinate_equality_iff (mass p A) (support p trees A s) (s ∈ T)).mp heq
  · intro hr
    rw [linearRisk_eq_coordinates]
    apply Finset.sum_congr rfl
    intro s _
    exact (coordinate_equality_iff (mass p A) (support p trees A s) (s ∈ T)).mpr (hr s)

theorem majority_rule (p : I → ℝ) (trees : I → Finset F) (A : Finset I) :
    MedianRule p trees A (majority p trees A) := by
  classical
  intro s
  by_cases hs : mass p A < 2 * support p trees A s
  · simp [majority, hs, le_of_lt hs]
  · simp [majority, hs, le_of_not_gt hs]

theorem rule_iff_between (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    MedianRule p trees A T ↔
      majority p trees A ⊆ T ∧ T ⊆ weakMajority p trees A := by
  classical
  constructor
  · intro h
    constructor
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      by_contra hn
      have ht := h s
      simp only [hn, if_false] at ht
      linarith
    · intro s hs
      have ht := h s
      simp only [hs, if_true] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, ht⟩
  · rintro ⟨hstrict, hweak⟩ s
    by_cases hs : s ∈ T
    · simpa only [hs, if_true] using (Finset.mem_filter.mp (hweak hs)).2
    · simp only [hs, if_false]
      by_contra h
      have hm : s ∈ majority p trees A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, lt_of_not_ge h⟩
      exact hs (hstrict hm)

theorem retainedRisk_eq_sum (p : I → ℝ) (trees : I → Finset F)
    (C : ℝ) (A : Finset I) (T : Finset F) :
    retainedRisk p trees C A T =
      ∑ i, p i * (if i ∈ A then dist T (trees i) else C) := by
  classical
  unfold retainedRisk linearRisk
  rw [mass_univ]
  unfold mass
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [mask, hi] <;> ring

theorem risk_le_retained (p : I → ℝ) (trees : I → Finset F)
    (hp : ∀ i, 0 ≤ p i) (C : ℝ) (A : Finset I) (T : Finset F) :
    risk p trees C T ≤ retainedRisk p trees C A T := by
  classical
  rw [retainedRisk_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp i)
  by_cases hi : i ∈ A
  · simpa [hi] using min_le_left (dist T (trees i)) C
  · simpa [hi] using min_le_right (dist T (trees i)) C

theorem risk_eq_active (p : I → ℝ) (trees : I → Finset F)
    (C : ℝ) (T : Finset F) :
    risk p trees C T = retainedRisk p trees C (active trees C T) T := by
  classical
  rw [retainedRisk_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : dist T (trees i) < C
  · simp [active, hi, min_eq_left (le_of_lt hi)]
  · simp [active, hi, min_eq_right (le_of_not_gt hi)]

theorem envelope_le_retained (p : I → ℝ) (trees : I → Finset F)
    (C : ℝ) (A : Finset I) (T : Finset F) :
    envelope p trees C A ≤ retainedRisk p trees C A T := by
  unfold envelope retainedRisk
  exact add_le_add_left (medianCost_le p trees A T) _

theorem retained_eq_envelope_iff (p : I → ℝ) (trees : I → Finset F)
    (C : ℝ) (A : Finset I) (T : Finset F) :
    retainedRisk p trees C A T = envelope p trees C A ↔ MedianRule p trees A T := by
  unfold retainedRisk envelope
  rw [add_right_cancel_iff, linearRisk_eq_iff]

theorem majority_risk_le_envelope (p : I → ℝ) (trees : I → Finset F)
    (hp : ∀ i, 0 ≤ p i) (C : ℝ) (A : Finset I) :
    risk p trees C (majority p trees A) ≤ envelope p trees C A := by
  have he := (retained_eq_envelope_iff p trees C A (majority p trees A)).mpr
    (majority_rule p trees A)
  exact le_trans (risk_le_retained p trees hp C A _) (le_of_eq he)

/-- An active retained sample is a clique in the strict 2C support graph. -/
theorem active_clique (trees : I → Finset F) (C : ℝ) (T : Finset F) :
    Clique trees C (active trees C T) := by
  classical
  intro i hi j hj _
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have htri := dist_triangle (trees i) T (trees j)
  rw [dist_symm (trees i) T] at htri
  linarith

/-- Completeness: every optimum attains a globally minimal retained-set line. -/
theorem optimal_active_certificate (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (T : Finset F)
    (hopt : Optimal p trees compat C T) :
    MedianRule p trees (active trees C T) T ∧
      (∀ A, envelope p trees C (active trees C T) ≤ envelope p trees C A) := by
  let A := active trees C T
  have hlo : envelope p trees C A ≤ risk p trees C T := by
    rw [risk_eq_active]
    exact envelope_le_retained p trees C A T
  have hhi : risk p trees C T ≤ envelope p trees C A :=
    le_trans (hopt _ (majority_feasible p trees compat hp ht A))
      (majority_risk_le_envelope p trees hp C A)
  have he : retainedRisk p trees C A T = envelope p trees C A := by
    rw [← risk_eq_active]
    exact le_antisymm hhi hlo
  refine ⟨(retained_eq_envelope_iff p trees C A T).mp he, ?_⟩
  intro B
  exact le_trans hlo (le_trans (hopt _ (majority_feasible p trees compat hp ht B))
    (majority_risk_le_envelope p trees hp C B))

/-- A minimum retained-set line and any compatible majority/tie choice certify optimality. -/
theorem retained_certificate_optimal (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (C : ℝ) (A : Finset I) (T : Finset F)
    (hr : MedianRule p trees A T)
    (hmin : ∀ B, Clique trees C B → envelope p trees C A ≤ envelope p trees C B) :
    Optimal p trees compat C T := by
  intro U _
  have he := (retained_eq_envelope_iff p trees C A T).mpr hr
  calc
    risk p trees C T ≤ retainedRisk p trees C A T := risk_le_retained p trees hp C A T
    _ = envelope p trees C A := he
    _ ≤ envelope p trees C (active trees C U) := hmin _ (active_clique trees C U)
    _ ≤ retainedRisk p trees C (active trees C U) U := envelope_le_retained p trees C _ U
    _ = risk p trees C U := (risk_eq_active p trees C U).symm

/-- Complete description of all compatible Bayes estimators, including tied refinements. -/
theorem optimal_iff_clique_consensus (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (T : Finset F)
    (_hT : Feasible compat T) :
    Optimal p trees compat C T ↔
      ∃ A, Clique trees C A ∧ MedianRule p trees A T ∧
        ∀ B, Clique trees C B → envelope p trees C A ≤ envelope p trees C B := by
  constructor
  · intro ho
    obtain ⟨hr, hm⟩ := optimal_active_certificate p trees compat hp ht C T ho
    exact ⟨active trees C T, active_clique trees C T, hr, fun B _ => hm B⟩
  · rintro ⟨A, _, hr, hm⟩
    exact retained_certificate_optimal p trees compat hp C A T hr hm

/-- Retained mass can only increase along the optimal cap path. -/
theorem retained_mass_monotone (p : I → ℝ) (trees : I → Finset F)
    (C D : ℝ) (hCD : C < D) (A B : Finset I)
    (hC : envelope p trees C A ≤ envelope p trees C B)
    (hD : envelope p trees D B ≤ envelope p trees D A) :
    mass p A ≤ mass p B := by
  by_contra hn
  have hmass : mass p B < mass p A := lt_of_not_ge hn
  have hprod : 0 < (D - C) * (mass p A - mass p B) :=
    mul_pos (sub_pos.mpr hCD) (sub_pos.mpr hmass)
  unfold envelope at hC hD
  nlinarith

theorem active_positive_of_below_ceiling (p : I → ℝ) (trees : I → Finset F)
    (hp : ∀ i, 0 ≤ p i) (C : ℝ) (T : Finset F)
    (hbelow : risk p trees C T < C * mass p univ) :
    ∃ i, 0 < p i ∧ dist T (trees i) < C := by
  classical
  by_contra hn
  have he : risk p trees C T = C * mass p univ := by
    rw [mass_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < p i
    · have hd : C ≤ dist T (trees i) :=
        le_of_not_gt (fun hdist => hn ⟨i, hi, hdist⟩)
      rw [min_eq_right hd]
      ring
    · have hz : p i = 0 := le_antisymm (le_of_not_gt hi) (hp i)
      simp [hz]
  linarith

theorem optimal_below_ceiling (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (hC : 0 < C)
    (j : I) (hpj : 0 < p j) (T : Finset F)
    (hopt : Optimal p trees compat C T) :
    risk p trees C T < C * mass p univ := by
  have hsum : risk p trees C (trees j) < ∑ i, p i * C := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i)
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [dist_self, min_eq_left (le_of_lt hC), mul_zero]
      exact mul_pos hpj hC
  have he : (∑ i, p i * C) = C * mass p univ := by
    rw [mass_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hsum
  exact lt_of_le_of_lt (hopt _ (ht j)) hsum

theorem active_mass_positive (p : I → ℝ) (trees : I → Finset F)
    (hp : ∀ i, 0 ≤ p i) (C : ℝ) (T : Finset F)
    (h : ∃ i, 0 < p i ∧ dist T (trees i) < C) :
    0 < mass p (active trees C T) := by
  classical
  obtain ⟨i, hi, hd⟩ := h
  have hm : i ∈ active trees C T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩
  have hle := Finset.single_le_sum (s := (univ : Finset I))
    (fun j _ => mask_nonneg p hp (active trees C T) j) (Finset.mem_univ i)
  have he : mask p (active trees C T) i = p i := by simp [mask, hm]
  rw [he] at hle
  exact lt_of_lt_of_le hi hle

theorem support_zero_unobserved (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (s : F) (hs : s ∉ observed trees) : support p trees A s = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  have hi : s ∉ trees i := by
    intro hin
    exact hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hin⟩)
  simp [hi]

/-- Every optimal tree uses observed splits and lies in a strict C-ball of positive support. -/
theorem optimal_observed_ball (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (hC : 0 < C)
    (j : I) (hpj : 0 < p j) (T : Finset F) (_hT : Feasible compat T)
    (hopt : Optimal p trees compat C T) :
    T ⊆ observed trees ∧ ∃ i, 0 < p i ∧ dist T (trees i) < C := by
  have hclose := active_positive_of_below_ceiling p trees hp C T
    (optimal_below_ceiling p trees compat hp ht C hC j hpj T hopt)
  have hmass := active_mass_positive p trees hp C T hclose
  obtain ⟨hr, _⟩ := optimal_active_certificate p trees compat hp ht C T hopt
  refine ⟨?_, hclose⟩
  intro s hs
  by_contra hn
  have hz := support_zero_unobserved p trees (active trees C T) s hn
  have hbound := hr s
  simp only [hs, if_true, hz, mul_zero] at hbound
  linarith

/-- The compatibility theorem specializes to actual anchored, nontrivial taxon splits. -/
theorem phylogenetic_majority {X : Type*} [Fintype X] [DecidableEq X] (anchor : X)
    [Fintype (CanonicalSplit X anchor)] [DecidableEq (CanonicalSplit X anchor)]
    (p : I → ℝ) (trees : I → Finset (CanonicalSplit X anchor))
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, Feasible SplitCompatible (trees i)) (A : Finset I) :
    Feasible SplitCompatible (majority p trees A) :=
  majority_feasible p trees SplitCompatible hp ht A

end
end LocalRF
