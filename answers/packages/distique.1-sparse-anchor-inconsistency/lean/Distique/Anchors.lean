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
      _ = ∑ _k∈extraCuts m a b u v, e := by rw [extraCuts, sum_filter]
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
    _ ≤ 2*m := by simp [cuts]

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
  rcases (eligible_iff hm ha hb).mp hi with ⟨him, haL, haR, hbL, hbR⟩
  let u := anchorLeft m i
  let v := anchorRight m i
  change a ≠ u at haL
  change b ≠ u at hbL
  have hv : ¬ v ≤ 1 := by
    dsimp [v, anchorRight]
    split_ifs <;> omega
  have hu0 : u = 0 ↔ i = 0 := by
    change anchorLeft m i = 0 ↔ i = 0
    unfold anchorLeft
    split_ifs <;> simp_all <;> omega
  have hu1 : u = 1 ↔ i = 1 := by
    change anchorLeft m i = 1 ↔ i = 1
    unfold anchorLeft
    split_ifs <;> simp_all <;> omega
  have hcount : twoLeft 1 a b u v ↔
      ((a=0 ∧ b=1) ∨ (a=1 ∧ b=0)) ∨
      (((a=0 ∨ b=0) ∧ i=1) ∨ ((a=1 ∨ b=1) ∧ i=0)) := by
    rw [← hu0, ← hu1]
    simp only [twoLeft, if_neg hv, add_zero]
    split_ifs <;> norm_num <;> omega
  have hmatch (hh : twoLeft 1 a b u v) : quartetMatch a b u v ↔
      (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by
    simp only [twoLeft, if_neg hv, add_zero] at hh
    simp only [quartetMatch, max_lt_iff, lt_min_iff]
    split_ifs at hh <;> omega
  change transformed (decide (quartetMatch a b u v)) (quartetLength m t 0 a b u v) = _
  by_cases hboth : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)
  · have hh := hcount.mpr (Or.inl hboth)
    simp [quartetLength, hh, (hmatch hh).mpr hboth, hboth, transformed]
    ring
  · by_cases hone : ((a=0 ∨ b=0) ∧ i=1) ∨ ((a=1 ∨ b=1) ∧ i=0)
    · have hh := hcount.mpr (Or.inr hone)
      have hnq : ¬ quartetMatch a b u v := fun hq => hboth ((hmatch hh).mp hq)
      simp [quartetLength, hh, hnq, hboth, hone, transformed]
    · have hh : ¬ twoLeft 1 a b u v := by simpa [hcount, hboth, hone]
      cases hj : decide (quartetMatch a b u v) <;>
        simp [quartetLength, hh, hboth, hone, transformed, f_zero]

lemma special_label (m a : ℕ) :
    a = 0 ∨ a = 1 ∨ a = 2*m-2 ∨ a = 2*m-1 ∨
      (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2*m-2 ∧ a ≠ 2*m-1) := by
  tauto

/-- The zero-edge average equals the five-block matrix, with both denominators. -/
theorem average_zero_eq_base {m a b : ℕ} {t : ℝ} (hm : 4 ≤ m)
    (ha : a < 2*m) (hb : b < 2*m) :
    average m t 0 a b = base m t (f t) a b := by
  have hy0 : 2*m-2 ≠ 0 := by omega
  have hy1 : 2*m-2 ≠ 1 := by omega
  have hY0 : 2*m-1 ≠ 0 := by omega
  have hY1 : 2*m-1 ≠ 1 := by omega
  have hyY : 2*m-2 ≠ 2*m-1 := by omega
  by_cases hab : a=b
  · subst b
    rcases special_label m a with (rfl | rfl | rfl | rfl | ⟨ha0,ha1,hay,haY⟩)
    all_goals try have ha0' := Ne.symm ha0
    all_goals try have ha1' := Ne.symm ha1
    all_goals simp [average, base, pulse, cherry, mates, ordinary, hy0, hy1, hY0, hY1,
      hyY, Ne.symm hy0, Ne.symm hy1, Ne.symm hY0, Ne.symm hY1, Ne.symm hyY, *]
  · have hraw : (∑ i ∈ eligible m a b, raw m t 0 a b i) =
        ∑ i ∈ eligible m a b, (beta +
          (if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then -f t
           else if ((a=0 ∨ b=0) ∧ i=1) ∨ ((a=1 ∨ b=1) ∧ i=0) then t else 0)) :=
      sum_congr rfl (fun i hi => raw_zero hm ha hb hab hi)
    have hcn : ((eligible m a b).card : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (eligible_card_pos hm ha hb)
    have h0 : (0 ∈ eligible m a b) ↔ slot m a ≠ 0 ∧ slot m b ≠ 0 := by
      simp only [eligible, mem_erase, mem_range]
      omega
    have h1 : (1 ∈ eligible m a b) ↔ slot m a ≠ 1 ∧ slot m b ≠ 1 := by
      simp only [eligible, mem_erase, mem_range]
      omega
    have hsa {x : ℕ} (hx : x < 2*m) : slot m x = 0 ↔ x = 0 ∨ x = 2*m-2 := by
      simpa [anchorLeft, anchorRight] using (anchor_incidence hm hx (show 0 < m by omega)).symm
    have hsb {x : ℕ} (hx : x < 2*m) : slot m x = 1 ↔ x = 1 ∨ x = 2*m-1 := by
      simpa [anchorLeft, anchorRight] using (anchor_incidence hm hx (show 1 < m by omega)).symm
    have h0a := hsa ha
    have h0b := hsa hb
    have h1a := hsb ha
    have h1b := hsb hb
    have hcard := eligible_card hm ha hb
    rw [average, if_neg hab, hraw, sum_add_distrib, sum_const, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hcn]
    rcases special_label m a with (rfl | rfl | rfl | rfl | ⟨ha0,ha1,hay,haY⟩) <;>
      rcases special_label m b with (rfl | rfl | rfl | rfl | ⟨hb0,hb1,hby,hbY⟩)
    all_goals try contradiction
    all_goals
      try have ha0' := Ne.symm ha0
      try have ha1' := Ne.symm ha1
      try have hay' := Ne.symm hay
      try have haY' := Ne.symm haY
      try have haRest : a/2 ≠ 0 := by omega
      try have hb0' := Ne.symm hb0
      try have hb1' := Ne.symm hb1
      try have hby' := Ne.symm hby
      try have hbY' := Ne.symm hbY
      try have hbRest : b/2 ≠ 0 := by omega
      have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
      have hm1 : (m : ℝ)-1 ≠ 0 := by linarith
      have hm2 : (m : ℝ)-2 ≠ 0 := by linarith
      simp [base, pulse, cherry, mates, ordinary, slot,
        hy0, hy1, hY0, hY1, hyY, Ne.symm hy0, Ne.symm hy1, Ne.symm hY0, Ne.symm hY1, Ne.symm hyY,
        Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 2 ≤ m by omega),
        hcard, h0, h1, h0a, h0b, h1a, h1b, *] <;> field_simp [hm1, hm2] <;> ring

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
