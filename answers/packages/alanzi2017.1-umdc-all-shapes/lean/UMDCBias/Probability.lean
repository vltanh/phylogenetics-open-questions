import UMDCBias.Five
import UMDCBias.CollapseTail

namespace UMDCBias
open scoped BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter

lemma mass_complement {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : Distribution p) (E : Ω → Prop) :
    mass p E + mass p (fun ω => ¬E ω) = 1 := by
  classical
  rw [mass, mass, ← Finset.sum_add_distrib]
  convert hp.2 using 1
  apply Finset.sum_congr rfl
  intro ω hω
  by_cases h : E ω <;> simp [h]

lemma mass_nonnegative {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : Distribution p) (E : Ω → Prop) :
    0 ≤ mass p E := by
  classical
  unfold mass
  apply Finset.sum_nonneg
  intro ω hω
  by_cases h : E ω <;> simp [h, hp.1 ω]

/-- Finite push-forward identity, with the good event included in the cells. -/
lemma partition_expectation {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (E : Ω → Prop) (index : Ω → ι) (f : ι → ℝ) :
    (∑ ω, p ω * (@ite ℝ (E ω) (Classical.propDecidable (E ω)) (f (index ω)) 0)) =
      ∑ j, mass p (fun ω => E ω ∧ index ω = j) * f j := by
  classical
  calc
    (∑ ω, p ω * (if E ω then f (index ω) else 0)) =
        ∑ ω, ∑ j, if E ω ∧ index ω = j then p ω * f j else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      by_cases h : E ω <;> simp [h, eq_comm]
    _ = ∑ j, ∑ ω, if E ω ∧ index ω = j then p ω * f j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mass, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω hω
      by_cases h : E ω ∧ index ω = j <;> simp [h]

/-- An exact finite-mixture estimate. The good part is a specified quotient law;
    outside it the real score difference may have either sign. -/
theorem finite_mixture_gap {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (hp : Distribution p) (E : Ω → Prop) (index : Ω → ι)
    (law f : ι → ℝ) (D : Ω → ℝ) {δ B ε : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (gap : (∑ j, law j * f j) = δ)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) = mass p E * law j)
    (good : ∀ ω, E ω → D ω = f (index ω))
    (bad : ∀ ω, ¬E ω → -B ≤ D ω)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    δ - (δ+B)*ε ≤ expectation p D := by
  classical
  have comparison : (∑ ω, p ω * (if E ω then f (index ω) else -B)) ≤ expectation p D := by
    apply Finset.sum_le_sum
    intro ω hω
    apply mul_le_mul_of_nonneg_left _ (hp.1 ω)
    by_cases h : E ω
    · simp [h, good ω h]
    · simpa only [if_neg h] using bad ω h
  have split : (∑ ω, p ω * (if E ω then f (index ω) else -B)) =
      (∑ ω, p ω * (if E ω then f (index ω) else 0)) - mass p (fun ω => ¬E ω) * B := by
    rw [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ω hω
    by_cases h : E ω <;> simp [h] <;> ring
  rw [split, partition_expectation p E index f] at comparison
  have good_sum : (∑ j, mass p (fun ω => E ω ∧ index ω = j) * f j) = mass p E * δ := by
    simp_rw [cells, mul_assoc]
    rw [← Finset.mul_sum, gap]
  rw [good_sum] at comparison
  have htotal := mass_complement p hp E
  have hcoef : 0 ≤ δ+B := add_nonneg hδ hB
  have hsmall := mul_le_mul_of_nonneg_left failure hcoef
  have hq : mass p E = 1 - mass p (fun ω => ¬E ω) := by linarith
  rw [hq] at comparison
  nlinarith

lemma core_expected_gap (kind : CoreKind) (X Y Z : ℝ) :
    (∑ j, coreLaw kind X Y Z j * coreScoreGap kind j) = coreGap kind X Y Z := by
  cases kind
  · exact (five_expected_gaps X Y Z).1
  · exact (five_expected_gaps X Y Z).2

lemma core_gap_positive (kind : CoreKind) {X Y Z : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) : 0 < coreGap kind X Y Z := by
  cases kind
  · exact (five_gaps_positive hX hY hZ).1
  · exact (five_gaps_positive hX hY hZ).2

lemma score_gap_of_good_graft {α : Type*} [DecidableEq α]
    (kind : CoreKind) {G S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (vG : ∀ i, (G i).Valid) (vS : ∀ i, (S i).Valid) (j : Fin 15) :
    scoreGap kind S (Tree.graft G (fiveGene j)) = coreScoreGap kind j := by
  have sepG : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa) := by
    intro i k hik; rw [same i, same k]; exact separated hik
  have h := Tree.five_grafted_gaps sepG same vG vS j
  cases kind
  · have heq := h.1
    rw [← (five_cost_table j).1, ← (five_cost_table j).2.1] at heq
    simp only [scoreGap, coreScoreGap, trueCore]
    exact_mod_cast heq
  · have heq := h.2
    rw [← (five_cost_table j).2.2, ← (five_cost_table j).2.1] at heq
    simp only [scoreGap, coreScoreGap, trueCore]
    exact_mod_cast heq

lemma score_gap_bound {α : Type*} [DecidableEq α] (kind : CoreKind)
    {S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (g : Tree α) (vg : g.Valid) (hn : 2 ≤ (Tree.graft S fiveC).taxa.card) :
    |scoreGap kind S g| ≤ differenceBudget kind (Tree.graft S fiveC).taxa.card := by
  have h := Tree.full_umdc_budget separated kind g vg hn
  cases kind <;> simp only [scoreGap, differenceBudget] <;> exact_mod_cast h

/-- This is the finite probability theorem for actual UMDC scores. On the good
    event the observed gene is a common-block graft, with arbitrary internal
    genealogies. The sole law input is the quotient's finite cell probabilities. -/
theorem grafted_expected_advantage {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (kind : CoreKind) (p : Ω → ℝ) (hp : Distribution p)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (vS : ∀ i, (S i).Valid) (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : Ω → Tree α) (vGene : ∀ ω, (gene ω).Valid)
    (E : Ω → Prop) (index : Ω → Fin 15) (inside : Ω → Fin 5 → Tree α)
    (good : ∀ ω, E ω → gene ω = Tree.graft (inside ω) (fiveGene (index ω)))
    (same : ∀ ω, E ω → ∀ i, (inside ω i).taxa = (S i).taxa)
    (valid : ∀ ω, E ω → ∀ i, (inside ω i).Valid)
    {X Y Z ε : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) =
      mass p E * coreLaw kind X Y Z j)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    coreGap kind X Y Z -
      (coreGap kind X Y Z + differenceBudget kind (Tree.graft S fiveC).taxa.card)*ε ≤
      expectation p (fun ω => scoreGap kind S (gene ω)) := by
  apply finite_mixture_gap p hp E index (coreLaw kind X Y Z) (coreScoreGap kind)
    (fun ω => scoreGap kind S (gene ω)) (core_gap_positive kind hX hY hZ).le
  · cases kind <;> simp only [differenceBudget] <;> positivity
  · exact core_expected_gap kind X Y Z
  · exact cells
  · intro ω hω
    rw [good ω hω]
    exact score_gap_of_good_graft kind separated (same ω hω) (valid ω hω) vS (index ω)
  · intro ω hω
    exact (abs_le.mp (score_gap_bound kind separated (gene ω) (vGene ω) hn)).1
  · exact failure

/-- Union bound for a finite collection of isolation failures; no independence
    between their events is required. -/
theorem isolation_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : Distribution p) (failure : ι → Ω → Prop) (T : ℝ)
    (tails : ∀ i, mass p (failure i) ≤ 3*Real.exp (-T)) :
    mass p (fun ω => ∃ i, failure i ω) ≤ 3*(Fintype.card ι:ℝ)*Real.exp (-T) := by
  classical
  have hunion : mass p (fun ω => ∃ i, failure i ω) ≤ ∑ i, mass p (failure i) := by
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro ω hω
    have nonneg : ∀ j : ι, 0 ≤ (if failure j ω then p ω else 0) := by
      intro j
      by_cases hj : failure j ω <;> simp [hj, hp.1 ω]
    by_cases h : ∃ i, failure i ω
    · rw [if_pos h]
      obtain ⟨i, hi⟩ := h
      calc
        p ω = (if failure i ω then p ω else 0) := by simp [hi]
        _ ≤ ∑ j, if failure j ω then p ω else 0 :=
          Finset.single_le_sum (f := fun j => if failure j ω then p ω else 0)
            (fun j _ => nonneg j) (Finset.mem_univ i)
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun j _ => nonneg j)
  calc
    mass p (fun ω => ∃ i, failure i ω) ≤ ∑ i, mass p (failure i) := hunion
    _ ≤ ∑ _i : ι, 3*Real.exp (-T) := Finset.sum_le_sum (fun i _ => tails i)
    _ = _ := by simp; ring

/-- An explicit finite stem threshold leaves at least half the strict quintet gap. -/
theorem isolation_threshold {δ B r T ε : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : 0 < r) (hT : Real.log (6*r*(δ+B)/δ) ≤ T)
    (hε : ε ≤ 3*r*Real.exp (-T)) : δ/2 ≤ δ-(δ+B)*ε := by
  have hsum : 0 < δ+B := add_pos_of_pos_of_nonneg hδ hB
  have harg : 0 < 6*r*(δ+B)/δ := by positivity
  have he : Real.exp (-T) ≤ δ/(6*r*(δ+B)) := by
    have h := Real.exp_le_exp.mpr (show -T ≤ -Real.log (6*r*(δ+B)/δ) by linarith)
    simpa only [Real.exp_neg, Real.exp_log harg, inv_div] using h
  have hden : 0 < 6*r*(δ+B) := by positivity
  have he' := (le_div_iff₀ hden).mp he
  have hprod := mul_le_mul_of_nonneg_left hε hsum.le
  nlinarith

end UMDCBias
