import Distique.Transform
namespace Distique
open Finset
noncomputable section

/-- The quartet topology predicate is exactly that of the literal prefix splits. -/
theorem prefix_quartets {m : ℕ} (hm : 4 ≤ m) : SameQuartets m (prefixSplits m) := by
  intro a b c d hv
  rcases hv with ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩
  constructor
  · rintro ⟨C,hC,hsep⟩
    rcases mem_image.mp hC with ⟨k,hk,rfl⟩
    simp only [sideSeparates, mem_range] at hsep
    unfold quartetMatch
    rcases hsep with hsep | hsep
    · left; simp only [max_lt_iff, lt_min_iff]; omega
    · right; simp only [max_lt_iff, lt_min_iff]; omega
  · intro hq
    rcases hq with hq | hq
    · have hlow : 1 ≤ max a b := by omega
      have hhigh : max a b ≤ 2*m-3 := by omega
      refine ⟨range (max a b-1+2), ?_, Or.inl ?_⟩
      · apply mem_image.mpr
        refine ⟨max a b-1, ?_, rfl⟩
        simp only [cuts, mem_range]; omega
      · simp only [mem_range]; omega
    · have hlow : 1 ≤ max c d := by omega
      have hhigh : max c d ≤ 2*m-3 := by omega
      refine ⟨range (max c d-1+2), ?_, Or.inr ?_⟩
      · apply mem_image.mpr
        refine ⟨max c d-1, ?_, rfl⟩
        simp only [cuts, mem_range]; omega
      · simp only [mem_range]; omega

/-- The length formula is the sum of the lengths of the separating prefix edges. -/
theorem prefix_length {m : ℕ} (hm : 4 ≤ m) (t e : ℝ) (a b u v : ℕ) :
    prefixLength m t e a b u v = quartetLength m t e a b u v := by
  have h0 : 0 ∈ cuts m := by simp [cuts]; omega
  let F : ℕ → ℝ := fun k => if twoLeft (k+1) a b u v then edgeWeight t e k else 0
  have hs := sum_erase_add (cuts m) F h0
  have hrest : (∑ k∈(cuts m).erase 0, F k) = e*(extraCuts m a b u v).card := by
    calc
      (∑ k∈(cuts m).erase 0, F k) =
          ∑ k∈(cuts m).erase 0, if twoLeft (k+1) a b u v then e else 0 := by
        apply sum_congr rfl
        intro k hk
        have hk0 : k≠0 := (mem_erase.mp hk).1
        simp [F, edgeWeight, hk0]
      _ = ∑ _k∈extraCuts m a b u v, e := by simp [extraCuts, sum_filter]
      _ = e*(extraCuts m a b u v).card := by simp; ring
  rw [hrest] at hs
  simpa [prefixLength, quartetLength, F, edgeWeight, add_comm] using hs.symm

lemma raw_symm (m : ℕ) (t e : ℝ) (a b i : ℕ) :
    raw m t e a b i = raw m t e b a i := by
  simp only [raw, quartetLength, extraCuts, twoLeft, quartetMatch, max_comm, min_comm,
    add_comm, add_left_comm, add_assoc]

lemma average_symm (m : ℕ) (t e : ℝ) (a b : ℕ) :
    average m t e a b = average m t e b a := by
  have he : eligible m a b = eligible m b a := by
    ext i
    simp only [eligible, mem_erase]
    tauto
  by_cases hab : a=b
  · subst b; rfl
  · simp only [average, if_neg hab, if_neg (Ne.symm hab), he]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact raw_symm m t e a b i

lemma slot_lt {m a : ℕ} (hm : 4 ≤ m) (ha : a < 2*m) : slot m a < m := by
  unfold slot
  split_ifs <;> omega

/-- Every taxon occurs in exactly the indicated anchor pair. -/
theorem anchor_incidence {m a i : ℕ} (hm : 4 ≤ m) (ha : a < 2*m) (hi : i < m) :
    (a = anchorLeft m i ∨ a = anchorRight m i) ↔ slot m a = i := by
  unfold anchorLeft anchorRight slot
  split_ifs <;> omega

lemma anchor_bounds {m i : ℕ} (hm : 4 ≤ m) (hi : i < m) :
    anchorLeft m i < 2*m ∧ anchorRight m i < 2*m ∧ anchorLeft m i ≠ anchorRight m i := by
  unfold anchorLeft anchorRight
  split_ifs <;> omega

lemma eligible_iff {m a b i : ℕ} (hm : 4 ≤ m) (ha : a < 2*m) (hb : b < 2*m) :
    i ∈ eligible m a b ↔ i < m ∧
      a ≠ anchorLeft m i ∧ a ≠ anchorRight m i ∧
      b ≠ anchorLeft m i ∧ b ≠ anchorRight m i := by
  by_cases hi : i < m
  · have hia := anchor_incidence hm ha hi
    have hib := anchor_incidence hm hb hi
    simp only [eligible, mem_erase, mem_range]
    tauto
  · simp [eligible, hi]

/-- A pair in different anchor pairs omits two matrices, not one. -/
theorem eligible_card {m a b : ℕ} (hm : 4 ≤ m) (ha : a < 2*m) (hb : b < 2*m) :
    (eligible m a b).card = if slot m a = slot m b then m-1 else m-2 := by
  have hsa : slot m a ∈ range m := mem_range.mpr (slot_lt hm ha)
  have hsb : slot m b ∈ range m := mem_range.mpr (slot_lt hm hb)
  by_cases h : slot m a = slot m b
  · simp [eligible, h, card_erase_of_mem hsb]
  · have hmem : slot m b ∈ (range m).erase (slot m a) := by
      simp [hsa, hsb, Ne.symm h]
    rw [eligible, card_erase_of_mem hmem, card_erase_of_mem hsa]
    simp [h, card_range]
    omega

lemma eligible_card_pos {m a b : ℕ} (hm : 4 ≤ m) (ha : a < 2*m) (hb : b < 2*m) :
    0 < (eligible m a b).card := by
  rw [eligible_card hm ha hb]
  split_ifs <;> omega

lemma extraCuts_bound (m a b u v : ℕ) : (extraCuts m a b u v).card ≤ 2*m := by
  calc
    (extraCuts m a b u v).card ≤ ((cuts m).erase 0).card := card_filter_le _ _
    _ ≤ (cuts m).card := card_le_card (erase_subset _ _)
    _ ≤ 2*m := by simp [cuts]; omega

/-- All internal edges, including the perturbed ones, have positive lengths. -/
theorem epsilon_positive {m : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 < t) :
    0 < eps m t ∧ eps m t < t := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  unfold eps
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 100*(2*m : ℝ)^2)).2
    nlinarith [sq_nonneg ((m : ℝ)-4)]

/-- The raw zero-edge table is derived from the literal prefix cuts and anchors. -/
lemma raw_zero {m a b i : ℕ} {t : ℝ} (hm : 4 ≤ m) (ha : a < 2*m)
    (hb : b < 2*m) (hab : a ≠ b) (hi : i ∈ eligible m a b) :
    raw m t 0 a b i = beta +
      (if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then -f t
       else if ((a=0 ∨ b=0) ∧ i=1) ∨ ((a=1 ∨ b=1) ∧ i=0) then t else 0) := by
  have hi' := (eligible_iff hm ha hb).mp hi
  have hiBound := anchor_bounds hm hi'.1
  rcases hi' with ⟨him, haL, haR, hbL, hbR⟩
  simp only [raw, quartetLength, zero_mul, add_zero]
  unfold anchorLeft anchorRight at *
  by_cases ha0 : a=0 <;> by_cases hb0 : b=0 <;>
    by_cases ha1 : a=1 <;> by_cases hb1 : b=1 <;>
    by_cases hi0 : i=0 <;> by_cases hi1 : i=1
  all_goals simp_all only [twoLeft, quartetMatch, transformed, f_zero,
      max_lt_iff, lt_min_iff]
  all_goals split_ifs at * <;> simp_all <;> try omega <;> ring

/-- The zero-edge average equals the five-block matrix, with both denominators. -/
theorem average_zero_eq_base {m a b : ℕ} {t : ℝ} (hm : 4 ≤ m)
    (ha : a < 2*m) (hb : b < 2*m) :
    average m t 0 a b = base m t (f t) a b := by
  have hn : 8 ≤ 2*m := by omega
  have hm1 : (m : ℝ)-1 ≠ 0 := by exact_mod_cast (show (m : ℤ)-1 ≠ 0 by omega)
  have hm2 : (m : ℝ)-2 ≠ 0 := by exact_mod_cast (show (m : ℤ)-2 ≠ 0 by omega)
  have hsa := slot_lt hm ha
  have hsb := slot_lt hm hb
  have hza : slot m a=0 ↔ a=0 ∨ a=2*m-2 := by unfold slot; split_ifs <;> omega
  have hzb : slot m b=0 ↔ b=0 ∨ b=2*m-2 := by unfold slot; split_ifs <;> omega
  have hoa : slot m a=1 ↔ a=1 ∨ a=2*m-1 := by unfold slot; split_ifs <;> omega
  have hob : slot m b=1 ↔ b=1 ∨ b=2*m-1 := by unfold slot; split_ifs <;> omega
  by_cases hab : a=b
  · subst b
    simp only [average, ↓reduceIte]
    simp only [base, pulse, cherry, mates, ordinary]
    split_ifs <;> simp_all <;> try omega <;> ring
  · have hraw : (∑ i ∈ eligible m a b, raw m t 0 a b i) =
        ∑ i ∈ eligible m a b, beta +
          (if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then -f t
           else if ((a=0 ∨ b=0) ∧ i=1) ∨ ((a=1 ∨ b=1) ∧ i=0) then t else 0) := by
      apply sum_congr rfl
      intro i hi
      exact raw_zero hm ha hb hab hi
    rw [average, if_neg hab, hraw]
    have hc := eligible_card hm ha hb
    have hcpos := eligible_card_pos hm ha hb
    have hcn : ((eligible m a b).card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
    have h0 : (0 ∈ eligible m a b) ↔ slot m a ≠ 0 ∧ slot m b ≠ 0 := by
      simp [eligible]; omega
    have h1 : (1 ∈ eligible m a b) ↔ slot m a ≠ 1 ∧ slot m b ≠ 1 := by
      simp [eligible]; omega
    by_cases ha0 : a=0 <;> by_cases ha1 : a=1 <;>
      by_cases hay : a=2*m-2 <;> by_cases haY : a=2*m-1 <;>
      by_cases hb0 : b=0 <;> by_cases hb1 : b=1 <;>
      by_cases hby : b=2*m-2 <;> by_cases hbY : b=2*m-1
    all_goals simp_all only [base, pulse, cherry, mates, ordinary, sum_add_distrib,
        sum_const, nsmul_eq_mul, sum_ite_eq, sum_ite_eq', mul_zero, zero_mul,
        one_mul, mul_one, zero_add, add_zero, sub_zero]
    all_goals split_ifs at * <;> simp_all <;> try omega
    all_goals simp only [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 2 ≤ m by omega)] at *
    all_goals push_cast at *
    all_goals field_simp [hm1, hm2, hcn] <;> ring_nf at * <;> nlinarith

/-- Uniformly small positive perturbation is derived from the prefix-edge count. -/
theorem average_near_zero {m : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 < t) :
    near (taxa m) (average m t (eps m t)) (average m t 0) (eta m t) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have he := (epsilon_positive hm ht).1.le
  have hη : 0 ≤ eta m t := by unfold eta; positivity
  intro a ha b hb
  have ha' : a < 2*m := by simpa [taxa] using ha
  have hb' : b < 2*m := by simpa [taxa] using hb
  by_cases hab : a=b
  · simp [average, hab, hη]
  · have hcpos : (0 : ℝ) < (eligible m a b).card := by
      exact_mod_cast eligible_card_pos hm ha' hb'
    have hpoint : ∀ i ∈ eligible m a b,
        |raw m t (eps m t) a b i - raw m t 0 a b i| ≤ eta m t := by
      intro i hi
      let u := anchorLeft m i
      let v := anchorRight m i
      let x : ℝ := if twoLeft 1 a b u v then t else 0
      have hx : 0 ≤ x := by dsimp [x]; split_ifs <;> linarith
      have hc : (extraCuts m a b u v).card ≤ 2*m := extraCuts_bound _ _ _ _ _
      have hcR : ((extraCuts m a b u v).card : ℝ) ≤ (2*m : ℝ) := by exact_mod_cast hc
      have hh : 0 ≤ eps m t * (extraCuts m a b u v).card := mul_nonneg he (by positivity)
      have htform := transformed_increment (decide (quartetMatch a b u v)) hx hh
      have hsize : 2*(eps m t*(extraCuts m a b u v).card) ≤ eta m t := by
        calc
          2*(eps m t*(extraCuts m a b u v).card) ≤ 2*(eps m t*(2*m : ℝ)) := by gcongr
          _ = eta m t := by unfold eps eta; field_simp; ring
      exact le_trans (by simpa [raw, quartetLength, x, u, v] using htform) hsize
    simp only [average, if_neg hab]
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hcpos]
    apply (div_le_iff₀ hcpos).2
    calc
      |∑ i ∈ eligible m a b, (raw m t (eps m t) a b i - raw m t 0 a b i)|
          ≤ ∑ i ∈ eligible m a b, |raw m t (eps m t) a b i - raw m t 0 a b i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ eligible m a b, eta m t := sum_le_sum hpoint
      _ = eta m t * (eligible m a b).card := by simp; ring

end
end Distique
