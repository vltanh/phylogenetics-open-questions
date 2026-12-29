import SimultaneousFactors.Algebra

noncomputable section
open scoped BigOperators

namespace SimultaneousFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

lemma graphFeatures_binary (i : ι) (c : Bool × (ι × ι)) :
    graphFeatures G i c = 0 ∨ graphFeatures G i c = 1 := by
  rcases c with ⟨b, a, z⟩
  cases b
  · by_cases h : G.Adj a z
    · have haz : a ≠ z := G.ne_of_adj h
      by_cases hia : i = a <;> by_cases hiz : i = z <;>
        simp_all [graphFeatures, delta]
    · by_cases hia : i = a <;> simp [graphFeatures, h, delta, hia]
  · by_cases h : G.Adj a z <;> by_cases hia : i = a <;>
      simp [graphFeatures, h, delta, hia]

lemma missing_zero_iff (R : Finset ι) : missingPairs G R = 0 ↔ Clique G R := by
  classical
  constructor
  · intro h a ha b hb hab
    have hrow := (Finset.sum_eq_zero_iff.mp h) a ha
    have hcell := (Finset.sum_eq_zero_iff.mp hrow) b hb
    by_contra hn
    simp [hab, hn] at hcell
  · intro h
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    by_cases hab : a = b
    · simp [hab]
    · simp [h a ha b hb hab]

lemma pair_count (R : Finset ι) :
    directedEdges G R + missingPairs G R = R.card * (R.card - 1) := by
  classical
  unfold directedEdges missingPairs
  rw [← Finset.sum_add_distrib]
  have hrow (a : ι) (ha : a ∈ R) :
      (∑ b ∈ R, if G.Adj a b then 1 else 0) +
      (∑ b ∈ R, if a ≠ b ∧ ¬G.Adj a b then 1 else 0) = R.card - 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ b ∈ R, if b = a then 0 else 1 := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a = b
        · subst b
          simp
        · by_cases he : G.Adj a b <;> simp [hab, Ne.symm hab, he]
      _ = (R.erase a).card := by simp [Finset.sum_ite, Finset.filter_ne', ha]
      _ = R.card - 1 := Finset.card_erase_of_mem ha
  calc
    _ = ∑ _a ∈ R, (R.card - 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hrow a ha
    _ = _ := by simp

lemma sum_graph_features (R : Finset ι) :
    (∑ c, (∑ i ∈ R, graphFeatures G i c) ^ 2) =
      2 * (Fintype.card ι : ℝ) * R.card + 2 * directedEdges G R := by
  classical
  let d : ι → ℝ := fun a => if a ∈ R then 1 else 0
  let e : ι → ι → ℝ := fun a b => if G.Adj a b then 1 else 0
  have hd : (∑ a, d a) = (R.card : ℝ) := by simp [d]
  have esymm (a b : ι) : e a b = e b a := by simp [e, G.adj_comm]
  have hcancel : (∑ a, ∑ b, e a b * d b) = ∑ a, ∑ b, e a b * d a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [esymm]
  have hed : (∑ a, ∑ b, e a b * d a * d b) = (directedEdges G R : ℝ) := by
    have houter : (∑ a, ∑ b, e a b * d a * d b) =
        ∑ a ∈ R, ∑ b, e a b * d a * d b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ R)
      intro a ha hn
      simp [d, hn]
    rw [houter]
    push_cast
    unfold directedEdges
    push_cast
    apply Finset.sum_congr rfl
    intro a ha
    have hinner : (∑ b, e a b * d a * d b) =
        ∑ b ∈ R, e a b * d a * d b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ R)
      intro b hb hn
      simp [d, hn]
    rw [hinner]
    apply Finset.sum_congr rfl
    intro b hb
    simp [d, e, ha, hb]
  have hpair (a b : ι) :
      (∑ i ∈ R, graphFeatures G i (false, a, b)) ^ 2 +
      (∑ i ∈ R, graphFeatures G i (true, a, b)) ^ 2 =
      2 * d a + e a b * d b - e a b * d a + 2 * (e a b * d a * d b) := by
    by_cases he : G.Adj a b <;> by_cases ha : a ∈ R <;> by_cases hb : b ∈ R <;>
      simp [graphFeatures, delta, Finset.sum_add_distrib, he, ha, hb, d, e]
      <;> norm_num
  calc
    _ = ∑ a, ∑ b,
        ((∑ i ∈ R, graphFeatures G i (false, a, b)) ^ 2 +
         (∑ i ∈ R, graphFeatures G i (true, a, b)) ^ 2) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rw [add_comm]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_add_distrib]
    _ = ∑ a, ∑ b,
        (2 * d a + e a b * d b - e a b * d a + 2 * (e a b * d a * d b)) := by
      simp_rw [hpair]
    _ = 2 * (Fintype.card ι : ℝ) * R.card + 2 * directedEdges G R := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [hcancel, hed]
      simp only [hd, Finset.card_univ]
      ring

lemma graph_energy (R : Finset ι) :
    energy (graphFeatures G) R = (R.card : ℝ) * (2 * Fintype.card ι) := by
  unfold energy
  rw [Finset.sum_comm]
  have hsingle (i : ι) : (∑ c, graphFeatures G i c ^ 2) = 2 * (Fintype.card ι : ℝ) := by
    have he : ({i} : Finset ι).filter (G.Adj i) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hj⟩
      exact G.irrefl hj
    simpa [directedEdges, he] using sum_graph_features G ({i} : Finset ι)
  simp_rw [hsingle]
  simp

lemma graph_within (R : Finset ι) (hR : R.Nonempty) :
    within (graphFeatures G) R =
      2 * (Fintype.card ι : ℝ) * (R.card - 1) - 2 * directedEdges G R / R.card := by
  have hr : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hR)
  unfold within
  rw [graph_energy]
  unfold potential
  rw [← Finset.sum_div, sum_graph_features]
  field_simp <;> ring

/-- Theorem 4 (`thm:clique`), exact gap: every missing unordered edge costs `4/r`. -/
theorem graph_gap (R : Finset ι) (hR : R.Nonempty) :
    graphThreshold G R.card - starGain (graphFeatures G) Finset.univ R =
      2 * (missingPairs G R : ℝ) / R.card := by
  have hu : (Finset.univ : Finset ι).Nonempty := hR.mono (Finset.subset_univ R)
  have hr : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hR)
  have hr1 : 1 ≤ R.card := Finset.card_pos.mpr hR
  have hp := congrArg (fun z : ℕ => (z : ℝ)) (pair_count G R)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one] at hp
  rw [star_scatter_identity _ _ _ (Finset.subset_univ R), graph_within G _ hu,
    graph_within G _ hR]
  simp only [Finset.card_univ, graphThreshold]
  calc
    _ = 2 * (R.card : ℝ) - 2 - 2 * directedEdges G R / R.card := by ring
    _ = 2 * (missingPairs G R : ℝ) / R.card := by
      field_simp [hr]
      nlinarith [hp]

theorem graph_threshold_iff (R : Finset ι) (hR : R.Nonempty) :
    graphThreshold G R.card ≤ starGain (graphFeatures G) Finset.univ R ↔ Clique G R := by
  have hr : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hg := graph_gap G R hR
  rw [← missing_zero_iff G R]
  constructor
  · intro h
    have hh : (missingPairs G R : ℝ) ≤ 0 := by
      have hdiv : 2 * (missingPairs G R : ℝ) / R.card ≤ 0 := by linarith
      have := (div_le_iff₀ hr).mp hdiv
      nlinarith
    exact_mod_cast (le_antisymm hh (Nat.cast_nonneg _))
  · intro h
    rw [h, Nat.cast_zero, mul_zero, zero_div] at hg
    linarith

/-- Theorem 4 (`thm:clique`): actual graph-to-star threshold equivalence. -/
theorem clique_reduction (r : ℕ) (hr : 0 < r) :
    (∃ R : Finset ι, R.card = r ∧
      graphThreshold G r ≤ starGain (graphFeatures G) Finset.univ R) ↔
    ∃ R : Finset ι, R.card = r ∧ Clique G R := by
  constructor <;> rintro ⟨R, hR, h⟩ <;> refine ⟨R, hR, ?_⟩
  · apply (graph_threshold_iff G R (Finset.card_pos.mp (hR.symm ▸ hr))).mp
    simpa [hR] using h
  · have ht := (graph_threshold_iff G R (Finset.card_pos.mp (hR.symm ▸ hr))).mpr h
    simpa [hR] using ht

end SimultaneousFactors
