import ClusterCoincidence.Main
import ClusterCoincidence.Markov

/-! A graph characterization of strictly positive cancellation, with cut certificates. -/
namespace ClusterCoincidence
open scoped BigOperators Matrix

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

theorem flowDenom_pos (s : ι → V) (x : V) : 0 < flowDenom s x := by
  unfold flowDenom
  have h : 0 ≤ ∑ j : ι, (if s j = x then 1 else 0 : ℝ) :=
    Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  linarith

theorem sum_by_source (s : ι → V) (f : V → ℝ) (g : ι → ℝ) :
    (∑ x, f x * ∑ j, if s j = x then g j else 0) = ∑ j, f (s j) * g j := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [mul_ite, eq_comm]

theorem flowTransition_nonneg (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (x y : V) : 0 ≤ flowTransition s p x y := by
  apply div_nonneg _ (le_of_lt (flowDenom_pos s x))
  apply add_nonneg
  · split_ifs <;> norm_num
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp_all)

theorem flowTransition_rows (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j, ∑ x, p j x = 1) (x : V) : ∑ y, flowTransition s p x y = 1 := by
  classical
  simp only [flowTransition]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm]
  have hsum : (∑ j : ι, ∑ y : V, if s j = x then p j y else 0) =
      ∑ j : ι, (if s j = x then 1 else 0 : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : s j = x <;> simp [h, hp]
  rw [hsum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact div_self (ne_of_gt (flowDenom_pos s x))

theorem flowEdge_transition_pos (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) {x y : V} (hxy : FlowEdge s p x y) :
    0 < flowTransition s p x y := by
  classical
  obtain ⟨j, hj, hpos⟩ := hxy
  have hle : p j y ≤ ∑ k : ι, if s k = x then p k y else 0 := by
    simpa [hj] using (Finset.single_le_sum
      (f := fun k => if s k = x then p k y else 0)
      (fun k _ => by split_ifs <;> simp_all) (Finset.mem_univ j))
  have hd : 0 ≤ (if x = y then 1 else 0 : ℝ) := by split_ifs <;> norm_num
  exact div_pos (by linarith) (flowDenom_pos s x)

theorem transition_positive_is_edge (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) {x y : V} (hxy : 0 < flowTransition s p x y) :
    x = y ∨ FlowEdge s p x y := by
  classical
  by_cases h : x = y
  · exact Or.inl h
  · right
    have hsum : 0 < ∑ j : ι, if s j = x then p j y else 0 := by
      have := (div_pos_iff_of_pos_right (flowDenom_pos s x)).mp hxy
      simpa [flowTransition, h] using this
    obtain ⟨j, hj, hpos⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun k _ => by split_ifs <;> simp_all)).mp hsum
    by_cases hs : s j = x
    · exact ⟨j, hs, by simpa [hs] using hpos⟩
    · simp [hs] at hpos

theorem transition_return (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hreturn : FlowReturn s p) :
    ∀ x y, 0 < flowTransition s p x y →
      Relation.ReflTransGen (fun a b => 0 < flowTransition s p a b) y x := by
  intro x y hxy
  rcases transition_positive_is_edge s p hp hxy with h | h
  · subst y
    exact .refl
  · exact Relation.ReflTransGen.mono
      (fun _ _ he => flowEdge_transition_pos s p hp he) _ _ (hreturn x y h)

/-- A positive stationary vector gives positive hyperarc weights by one explicit division. -/
theorem stationary_gives_flow (s : ι → V) (p : ι → V → ℝ) (v : V → ℝ)
    (hv : ∀ x, 0 < v x)
    (hs : ∀ y, ∑ x, flowTransition s p x y * v x = v y) :
    (∀ j, 0 < v (s j) / flowDenom s (s j)) ∧
      (∀ y, flowImbalance s p (fun j => v (s j) / flowDenom s (s j)) y = 0) := by
  classical
  constructor
  · intro j
    exact div_pos (hv _) (flowDenom_pos _ _)
  · intro y
    have hin : (∑ j, (v (s j) / flowDenom s (s j)) * p j y) =
        v y - v y / flowDenom s y := by
      have hsum := hs y
      have hexpand : (∑ x, flowTransition s p x y * v x) =
          v y / flowDenom s y + ∑ j, (v (s j) / flowDenom s (s j)) * p j y := by
        have hterm : ∀ x, flowTransition s p x y * v x =
            (if x = y then v x / flowDenom s x else 0) +
              (v x / flowDenom s x) * (∑ j, if s j = x then p j y else 0) := by
          intro x
          unfold flowTransition
          split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, sum_by_source]
        simp
      rw [hexpand] at hsum
      linarith
    have hout : (∑ j, (v (s j) / flowDenom s (s j)) *
        (if s j = y then 1 else 0)) = v y - v y / flowDenom s y := by
      have hrewrite : (∑ j, (v (s j) / flowDenom s (s j)) *
          (if s j = y then 1 else 0)) =
          (v y / flowDenom s y) * (∑ j, if s j = y then 1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : s j = y <;> simp [h]
      rw [hrewrite]
      have hd := ne_of_gt (flowDenom_pos s y)
      have hid : (∑ j : ι, (if s j = y then 1 else 0 : ℝ)) = flowDenom s y - 1 := by
        simp [flowDenom]
      rw [hid]
      field_simp [hd]
      <;> ring
    unfold flowImbalance
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hout, hin, sub_self]

theorem flow_of_return [Nonempty V] (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hn : ∀ j, ∑ x, p j x = 1)
    (hreturn : FlowReturn s p) :
    ∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ ∀ x, flowImbalance s p w x = 0 := by
  obtain ⟨v, hv, hs⟩ := stochastic_positive_stationary (flowTransition s p)
    (flowTransition_nonneg s p hp) (flowTransition_rows s p hn)
    (transition_return s p hp hreturn)
  exact ⟨_, stationary_gives_flow s p v hv hs⟩

theorem flow_cut_sum (s : ι → V) (p : ι → V → ℝ) (w : ι → ℝ) (S : Finset V) :
    (∑ x ∈ S, flowImbalance s p w x) = ∑ j, w j * flowCutDefect s p S j := by
  classical
  unfold flowImbalance flowCutDefect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  simp [eq_comm]

/-- A failed return path supplies a closed taxon set with nonpositive column sums,
one of them strictly negative. This certificate excludes every positive weighting. -/
theorem no_return_cut (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hn : ∀ j, ∑ x, p j x = 1)
    {a b : V} (hab : FlowEdge s p a b)
    (hback : ¬ Relation.ReflTransGen (FlowEdge s p) b a) :
    ∃ S : Finset V, (∀ j, flowCutDefect s p S j ≤ 0) ∧
      ∃ j, flowCutDefect s p S j < 0 := by
  classical
  let S := Finset.univ.filter (fun x => Relation.ReflTransGen (FlowEdge s p) b x)
  have hmem : ∀ x, x ∈ S ↔ Relation.ReflTransGen (FlowEdge s p) b x := by
    intro x
    simp [S]
  have hc : ∀ j, s j ∈ S → ∀ y, 0 < p j y → y ∈ S := by
    intro j hj y hy
    exact (hmem y).mpr (((hmem (s j)).mp hj).tail ⟨j, rfl, hy⟩)
  have hinside : ∀ j, s j ∈ S → (∑ x ∈ S, p j x) = 1 := by
    intro j hj
    calc
      (∑ x ∈ S, p j x) = ∑ x : V, p j x := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro x hx hxS
        exact le_antisymm (le_of_not_gt (fun h => hxS (hc j hj x h))) (hp j x)
      _ = 1 := hn j
  refine ⟨S, ?_, ?_⟩
  · intro j
    by_cases hj : s j ∈ S
    · simp [flowCutDefect, hj, hinside j hj]
    · have hm : 0 ≤ ∑ x ∈ S, p j x := Finset.sum_nonneg (fun x _ => hp j x)
      simp only [flowCutDefect, hj, if_false, zero_sub]
      linarith
  · obtain ⟨j, hja, hjb⟩ := hab
    have hjaS : s j ∉ S := by
      rw [hja]
      exact fun h => hback ((hmem a).mp h)
    have hbS : b ∈ S := (hmem b).mpr .refl
    have hm : 0 < ∑ x ∈ S, p j x :=
      lt_of_lt_of_le hjb (Finset.single_le_sum (fun x _ => hp j x) hbS)
    refine ⟨j, ?_⟩
    simp only [flowCutDefect, hjaS, if_false, zero_sub]
    linarith

theorem positive_flow_iff_return [Nonempty V] (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hn : ∀ j, ∑ x, p j x = 1) :
    (∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ ∀ x, flowImbalance s p w x = 0) ↔
      FlowReturn s p := by
  classical
  constructor
  · rintro ⟨w, hw, hz⟩ a b hab
    by_contra hback
    obtain ⟨S, hle, j, hj⟩ := no_return_cut s p hp hn hab hback
    have hsum : (∑ k : ι, w k * flowCutDefect s p S k) < 0 := by
      have := Finset.sum_lt_sum
        (fun k (_ : k ∈ (Finset.univ : Finset ι)) => mul_nonpos_of_nonneg_of_nonpos
          (le_of_lt (hw k)) (hle k))
        ⟨j, Finset.mem_univ j, mul_neg_of_pos_of_neg (hw j) hj⟩
      simpa using this
    have heq : (∑ k : ι, w k * flowCutDefect s p S k) = 0 := by
      rw [← flow_cut_sum]
      simp [hz]
    linarith
  · exact flow_of_return s p hp hn

theorem discrepancy_probability (d : ι → V → ℝ) (s : ι → V)
    (hz : ∀ j, ∑ x, d j x = 0) (hpos : ∀ j, 0 ≤ d j (s j))
    (hother : ∀ j x, x ≠ s j → d j x ≤ 0) :
    (∀ j x, 0 ≤ discrepancyProbability d s j x) ∧
      (∀ j, ∑ x, discrepancyProbability d s j x = 1) := by
  classical
  have ha : ∀ j, 0 < 1 + d j (s j) := fun j => by linarith [hpos j]
  constructor
  · intro j x
    by_cases hx : s j = x
    · subst x
      have hdiv : d j (s j) / (1 + d j (s j)) ≤ 1 :=
        (div_le_one (ha j)).mpr (by linarith)
      simp only [discrepancyProbability, if_true]
      linarith
    · have hdiv : d j x / (1 + d j (s j)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hother j x (Ne.symm hx)) (le_of_lt (ha j))
      simp only [discrepancyProbability, hx, if_false, zero_sub]
      linarith
  · intro j
    simp only [discrepancyProbability]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hz]
    simp [eq_comm]

/-- The graph criterion applies to zero columns and arbitrary zero-sum columns with one
positive coordinate; the other coordinates and the cluster sizes are unrestricted. -/
theorem one_source_cancellation_iff [Nonempty V] (d : ι → V → ℝ) (s : ι → V)
    (hz : ∀ j, ∑ x, d j x = 0) (hpos : ∀ j, 0 ≤ d j (s j))
    (hother : ∀ j x, x ≠ s j → d j x ≤ 0) :
    (∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ ∀ x, (∑ j, w j * d j x) = 0) ↔
      FlowReturn s (discrepancyProbability d s) := by
  classical
  have ha : ∀ j, 0 < 1 + d j (s j) := fun j => by linarith [hpos j]
  obtain ⟨hp, hn⟩ := discrepancy_probability d s hz hpos hother
  have hterm : ∀ j x,
      (if s j = x then (1 : ℝ) else 0) - discrepancyProbability d s j x =
        d j x / (1 + d j (s j)) := by
    intro j x
    unfold discrepancyProbability
    ring
  constructor
  · rintro ⟨w, hw, heq⟩
    apply (positive_flow_iff_return s (discrepancyProbability d s) hp hn).mp
    refine ⟨fun j => w j * (1 + d j (s j)), fun j => mul_pos (hw j) (ha j), ?_⟩
    intro x
    unfold flowImbalance
    simp_rw [hterm]
    have hrow : ∀ j, (w j * (1 + d j (s j))) *
        (d j x / (1 + d j (s j))) = w j * d j x := by
      intro j
      field_simp [ne_of_gt (ha j)]
      <;> ring
    simp_rw [hrow]
    exact heq x
  · intro hreturn
    obtain ⟨a, ha, heq⟩ := (positive_flow_iff_return s
      (discrepancyProbability d s) hp hn).mpr hreturn
    refine ⟨fun j => a j / (1 + d j (s j)), fun j => div_pos (ha j) (by linarith [hpos j]), ?_⟩
    intro x
    have h := heq x
    unfold flowImbalance at h
    simp_rw [hterm] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem cluster_difference_complete (F : Finset (Finset V)) (hF : Valid F) (C : F) :
    (∑ x : V, clusterDifference F C x) = 0 := by
  unfold clusterDifference
  rw [Finset.sum_sub_distrib, es_complete hF C.property,
    uniform_complete (hF C C.property), sub_self]

theorem score_difference_subtype (F : Finset (Finset V)) (w : Finset V → ℝ) (x : V) :
    (∑ C : F, w C * clusterDifference F C x) = ES F w x - FP F w x := by
  unfold clusterDifference
  rw [Finset.sum_coe_sort (s := F) (f := fun C => w C * (esCoeff F C x - uniformCoeff C x))]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  rfl

/-- Fixed-positive coincidence for the original FP and ES definitions, on the complete
one-source discrepancy class. Zero columns are retained and create only harmless self-loops. -/
theorem cluster_one_source_iff [Nonempty V] (F : Finset (Finset V)) (hF : Valid F)
    (s : F → V) (hpos : ∀ C, 0 ≤ clusterDifference F C (s C))
    (hother : ∀ C x, x ≠ s C → clusterDifference F C x ≤ 0) :
    (∃ w : Finset V → ℝ, PositiveWeights F w ∧ ∀ x, ES F w x = FP F w x) ↔
      FlowReturn s (discrepancyProbability (clusterDifference F) s) := by
  classical
  have hgeneric := one_source_cancellation_iff (clusterDifference F) s
    (cluster_difference_complete F hF) hpos hother
  constructor
  · rintro ⟨w, hw, heq⟩
    apply hgeneric.mp
    refine ⟨fun C => w C, fun C => hw C C.property, ?_⟩
    intro x
    rw [score_difference_subtype, heq, sub_self]
  · intro hreturn
    obtain ⟨a, ha, heq⟩ := hgeneric.mpr hreturn
    let w : Finset V → ℝ := fun C => if hC : C ∈ F then a ⟨C, hC⟩ else 1
    have hcoe : ∀ C : F, w C = a C := by
      intro C
      simp [w, C.property]
    refine ⟨w, ?_, ?_⟩
    · intro C hC
      simpa [w, hC] using ha ⟨C, hC⟩
    · intro x
      apply sub_eq_zero.mp
      rw [← score_difference_subtype]
      simp_rw [hcoe]
      exact heq x

end ClusterCoincidence
