import SpeciesSplit.Defs

namespace SpeciesSplit

open scoped BigOperators

variable {ι α : Type*}

theorem cut_nonneg (a b : Bool) : 0 ≤ cut a b := by
  unfold cut
  split <;> norm_num

theorem cut_le_one (a b : Bool) : cut a b ≤ 1 := by
  unfold cut
  split <;> norm_num

theorem mono_cut_identity (a b c : Bool) :
    2 * mono a b c + cut a b + cut a c + cut b c = 2 := by
  cases a <;> cases b <;> cases c <;> norm_num [mono, cut]

theorem mono_clone_identity (a b c : Bool) :
    mono a b c = (1 - cut a b) * (1 - cut a c) := by
  cases a <;> cases b <;> cases c <;> norm_num [mono, cut]

theorem duplication_triplet (t : Triple α) (color : α → Bool) :
    duplication color (tripleTree t) = cut (color t.a) (color t.b) := by
  cases ha : color t.a <;> cases hb : color t.b <;> cases hc : color t.c <;>
    simp [duplication, tripleTree, rootImage, joinImage, cut, ha, hb, hc]

theorem neutral_match_value : neutralMatch = 1 / 3 := by
  norm_num [neutralMatch, Fin.sum_univ_succ]

theorem neutral_penalty_value : 1 / neutralMatch - 1 = 2 := by
  rw [neutral_match_value]
  norm_num

theorem pair_count_value (r : ℕ) : pairCount r = r.choose 2 := by
  simp [pairCount]

theorem profile_signed_cut (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w penalty : ℚ) (color : α → Bool) :
    profileScore I r T w penalty color =
      profileConstant I r w penalty + signedRows I r T w penalty color := by
  have local_identity (i : ι) :
      (1 - w) * (r i : ℚ) * duplication color (tripleTree (T i)) +
          (w * penalty / dataSize I r) * (pairCount (r i) : ℚ) *
            mono (color (T i).a) (color (T i).b) (color (T i).c) =
        (w * penalty / dataSize I r) * (pairCount (r i) : ℚ) +
          ((1 - w) * (r i : ℚ) * cut (color (T i).a) (color (T i).b) -
           w * penalty / (2 * dataSize I r) * (pairCount (r i) : ℚ) *
             (cut (color (T i).a) (color (T i).b) +
              cut (color (T i).a) (color (T i).c) +
              cut (color (T i).b) (color (T i).c))) := by
    rw [duplication_triplet]
    have hm := mono_cut_identity (color (T i).a) (color (T i).b) (color (T i).c)
    have hm' : mono (color (T i).a) (color (T i).b) (color (T i).c) =
        1 - (cut (color (T i).a) (color (T i).b) +
          cut (color (T i).a) (color (T i).c) +
          cut (color (T i).b) (color (T i).c)) / 2 := by linarith
    rw [hm']
    simp only [div_mul_eq_div_div]
    ring
  calc
    profileScore I r T w penalty color =
        ∑ i ∈ I, ((1 - w) * (r i : ℚ) * duplication color (tripleTree (T i)) +
          (w * penalty / dataSize I r) * (pairCount (r i) : ℚ) *
            mono (color (T i).a) (color (T i).b) (color (T i).c)) := by
      simp only [profileScore, profileDup, profileStructure, Finset.sum_add_distrib,
        Finset.mul_sum, div_eq_mul_inv, mul_assoc]
    _ = ∑ i ∈ I, ((w * penalty / dataSize I r) * (pairCount (r i) : ℚ) +
          ((1 - w) * (r i : ℚ) * cut (color (T i).a) (color (T i).b) -
           w * penalty / (2 * dataSize I r) * (pairCount (r i) : ℚ) *
             (cut (color (T i).a) (color (T i).b) +
              cut (color (T i).a) (color (T i).c) +
              cut (color (T i).b) (color (T i).c)))) :=
      Finset.sum_congr rfl (fun i _ => local_identity i)
    _ = profileConstant I r w penalty + signedRows I r T w penalty color := by
      simp only [profileConstant, signedRows, Finset.sum_add_distrib, Finset.mul_sum]

theorem clone_score_formula (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) :
    cloneScore I u v w color clone =
      2 * (1 - w) * mismatchMass I u color clone +
      w / (I.card : ℚ) *
        ∑ e ∈ I, mono (color (u e)) (clone (u e)) (color (v e)) := by
  have hd : profileDup I (fun _ => 2) (fun e => cloneTriple (u e) (v e))
      (Sum.elim color clone) = 2 * mismatchMass I u color clone := by
    simp only [profileDup, duplication_triplet, cloneTriple, Sum.elim_inl,
      Sum.elim_inr, mismatchMass, Finset.mul_sum, Nat.cast_ofNat]
  have hg : dataSize I (fun _ => 2) = (I.card : ℚ) * 2 := by
    simp [dataSize]
  have hp : pairCount 2 = 1 := by
    rw [pair_count_value]
    norm_num
  unfold cloneScore profileScore
  rw [hd]
  simp only [profileStructure, hg, hp, cloneTriple, Sum.elim_inl, Sum.elim_inr,
    Nat.cast_one, one_mul]
  simp only [div_mul_eq_div_div]
  ring

theorem aligned_score (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color : α → Bool) :
    cloneScore I u v w color color =
      w / (I.card : ℚ) * ((I.card : ℚ) - cutMass I u v color) := by
  rw [clone_score_formula]
  have hm (e : ι) : mono (color (u e)) (color (u e)) (color (v e)) =
      1 - cut (color (u e)) (color (v e)) := by
    cases ha : color (u e) <;> cases hb : color (v e) <;> norm_num [mono, cut, ha, hb]
  have aligned : mismatchMass I u color color = 0 := by simp [mismatchMass, cut]
  rw [aligned, mul_zero, zero_add]
  simp only [hm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, cutMass]

theorem clone_edge_bound (a b c : Bool) (w m : ℚ) (hw : 0 ≤ w) (hm : 0 < m) :
    w / m * (1 - cut a c) + (2 * (1 - w) - w / m) * cut a b ≤
      2 * (1 - w) * cut a b + w / m * mono a b c := by
  have hdiv : 0 ≤ w / m := div_nonneg hw (le_of_lt hm)
  cases a <;> cases b <;> cases c <;> norm_num [mono, cut] <;> linarith

theorem clone_score_lower (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) (hw : 0 ≤ w) (hm : 0 < (I.card : ℚ)) :
    w / (I.card : ℚ) * ((I.card : ℚ) - cutMass I u v color) +
      (2 * (1 - w) - w / (I.card : ℚ)) * mismatchMass I u color clone ≤
    cloneScore I u v w color clone := by
  have h := Finset.sum_le_sum (s := I) (fun e _ =>
    clone_edge_bound (color (u e)) (clone (u e)) (color (v e)) w (I.card : ℚ) hw hm)
  simpa only [clone_score_formula, mismatchMass, cutMass, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one] using h

theorem clone_alignment_strict (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) (hw : 0 ≤ w) (hm : 0 < (I.card : ℚ))
    (hgap : 0 < 2 * (1 - w) - w / (I.card : ℚ))
    (hmis : 0 < mismatchMass I u color clone) :
    cloneScore I u v w color color < cloneScore I u v w color clone := by
  have hl := clone_score_lower I u v w color clone hw hm
  have hp := mul_pos hgap hmis
  rw [aligned_score]
  linarith

theorem default_alignment (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (hm : 1 ≤ (I.card : ℚ)) :
    cloneScore I u v (1 / 2) color color ≤ cloneScore I u v (1 / 2) color clone := by
  have hm0 : 0 < (I.card : ℚ) := lt_of_lt_of_le (by norm_num) hm
  have hsmall : (1 / 2 : ℚ) / (I.card : ℚ) ≤ 1 := by
    apply (div_le_iff₀ hm0).2
    linarith
  have hn : 0 ≤ mismatchMass I u color clone :=
    Finset.sum_nonneg (fun e _ => cut_nonneg (color (u e)) (clone (u e)))
  have hk : 0 ≤ 2 * (1 - (1 / 2 : ℚ)) - (1 / 2 : ℚ) / (I.card : ℚ) := by
    linarith
  have hl := clone_score_lower I u v (1 / 2) color clone (by norm_num) hm0
  have hp := mul_nonneg hk hn
  rw [aligned_score]
  linarith

theorem proper_of_positive_cut (I : Finset ι) (u v : ι → α)
    (color : α → Bool) (h : 0 < cutMass I u v color) : Proper color := by
  by_contra hn
  unfold Proper at hn
  push Not at hn
  have hz : cutMass I u v color = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp [cut, hn (u e) (v e)]
  linarith

theorem proper_sum_lift (color : α → Bool) (h : Proper color) :
    Proper (Sum.elim color color : α ⊕ α → Bool) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨Sum.inl a, Sum.inl b, hab⟩

theorem default_reduction (I : Finset ι) (u v : ι → α) (K : ℚ)
    (hm : 1 ≤ (I.card : ℚ)) (hK : 0 < K) :
    (∃ color : α → Bool, K ≤ cutMass I u v color) ↔
      ∃ color clone : α → Bool, Proper (Sum.elim color clone : α ⊕ α → Bool) ∧
        cloneScore I u v (1 / 2) color clone ≤
          ((I.card : ℚ) - K) / (2 * (I.card : ℚ)) := by
  have hm0 : 0 < (I.card : ℚ) := lt_of_lt_of_le (by norm_num) hm
  have hd : 0 < 2 * (I.card : ℚ) := mul_pos (by norm_num) hm0
  have align (color : α → Bool) : cloneScore I u v (1 / 2) color color =
      ((I.card : ℚ) - cutMass I u v color) / (2 * (I.card : ℚ)) := by
    rw [aligned_score]
    ring
  constructor
  · rintro ⟨color, hc⟩
    refine ⟨color, color, proper_sum_lift color (proper_of_positive_cut I u v color
      (lt_of_lt_of_le hK hc)), ?_⟩
    rw [align]
    exact (div_le_div_iff_of_pos_right hd).2 (by linarith)
  · rintro ⟨color, clone, _, hs⟩
    refine ⟨color, ?_⟩
    have hb := le_trans (default_alignment I u v color clone hm) hs
    rw [align] at hb
    have hh := (div_le_div_iff_of_pos_right hd).1 hb
    linarith

theorem cut_capacity_nonnegative (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (hS : NegativeCover I u v weight S)
    (e : ι) (he : e ∈ I) (hu : u e ∉ S) (hv : v e ∉ S) : 0 ≤ weight e := by
  by_contra hn
  have hneg : weight e < 0 := lt_of_not_ge hn
  rcases hS e he hneg with h | h
  · exact hu h
  · exact hv h

theorem residual_score_identity (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins color : α → Bool) (h : Agrees S color pins) :
    graphScore I u v weight color = residualScore I u v weight S pins color := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : u e ∈ S <;> by_cases hv : v e ∈ S
  · simp [residualEdge, hu, hv, h _ hu, h _ hv]
  · simp [residualEdge, hu, hv, h _ hu]
  · simp [residualEdge, hu, hv, h _ hv]
  · simp [residualEdge, hu, hv]

theorem unary_shift (a b : ℚ) (color : Bool) :
    (if color then b else a) =
      min a b + (if color then b - min a b else a - min a b) ∧
      0 ≤ a - min a b ∧ 0 ≤ b - min a b := by
  have ha := min_le_left a b
  have hb := min_le_right a b
  cases color <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    constructor
  · ring
  · constructor <;> linarith
  · ring
  · constructor <;> linarith

theorem conditional_minimum_lifts (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins best : α → Bool)
    (hb : Agrees S best pins)
    (hmin : ∀ color, Agrees S color pins →
      residualScore I u v weight S pins best ≤ residualScore I u v weight S pins color) :
    ∀ color, Agrees S color pins →
      graphScore I u v weight best ≤ graphScore I u v weight color := by
  intro color hc
  rw [residual_score_identity I u v weight S pins best hb,
    residual_score_identity I u v weight S pins color hc]
  exact hmin color hc

end SpeciesSplit
