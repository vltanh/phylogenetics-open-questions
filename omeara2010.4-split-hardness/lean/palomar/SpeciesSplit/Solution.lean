import SpeciesSplit.Main

namespace SpeciesSplitChallenge

open SpeciesSplit
open scoped BigOperators
variable {ι α : Type*}

theorem cut_nonneg (a b : Bool) : 0 ≤ cut a b := by
  exact SpeciesSplit.cut_nonneg a b

theorem cut_le_one (a b : Bool) : cut a b ≤ 1 := by
  exact SpeciesSplit.cut_le_one a b

theorem mono_cut_identity (a b c : Bool) :
    2 * mono a b c + cut a b + cut a c + cut b c = 2 := by
  exact SpeciesSplit.mono_cut_identity a b c

theorem mono_clone_identity (a b c : Bool) :
    mono a b c = (1 - cut a b) * (1 - cut a c) := by
  exact SpeciesSplit.mono_clone_identity a b c

theorem duplication_triplet (t : Triple α) (color : α → Bool) :
    duplication color (tripleTree t) = cut (color t.a) (color t.b) := by
  exact SpeciesSplit.duplication_triplet t color

theorem neutral_match_value : neutralMatch = 1 / 3 := by
  exact SpeciesSplit.neutral_match_value

theorem neutral_penalty_value : 1 / neutralMatch - 1 = 2 := by
  exact SpeciesSplit.neutral_penalty_value

theorem pair_count_value (r : ℕ) : pairCount r = r.choose 2 := by
  exact SpeciesSplit.pair_count_value r

theorem profile_signed_cut (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w penalty : ℚ) (color : α → Bool) :
    profileScore I r T w penalty color =
      profileConstant I r w penalty + signedRows I r T w penalty color := by
  exact SpeciesSplit.profile_signed_cut I r T w penalty color

theorem clone_score_formula (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) :
    cloneScore I u v w color clone =
      2 * (1 - w) * mismatchMass I u color clone +
      w / (I.card : ℚ) *
        ∑ e ∈ I, mono (color (u e)) (clone (u e)) (color (v e)) := by
  exact SpeciesSplit.clone_score_formula I u v w color clone

theorem aligned_score (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color : α → Bool) :
    cloneScore I u v w color color =
      w / (I.card : ℚ) * ((I.card : ℚ) - cutMass I u v color) := by
  exact SpeciesSplit.aligned_score I u v w color

theorem clone_edge_bound (a b c : Bool) (w m : ℚ) (hw : 0 ≤ w) (hm : 0 < m) :
    w / m * (1 - cut a c) + (2 * (1 - w) - w / m) * cut a b ≤
      2 * (1 - w) * cut a b + w / m * mono a b c := by
  exact SpeciesSplit.clone_edge_bound a b c w m hw hm

theorem clone_score_lower (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) (hw : 0 ≤ w) (hm : 0 < (I.card : ℚ)) :
    w / (I.card : ℚ) * ((I.card : ℚ) - cutMass I u v color) +
      (2 * (1 - w) - w / (I.card : ℚ)) * mismatchMass I u color clone ≤
    cloneScore I u v w color clone := by
  exact SpeciesSplit.clone_score_lower I u v w color clone hw hm

theorem clone_alignment_strict (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) (hw : 0 ≤ w) (hm : 0 < (I.card : ℚ))
    (hgap : 0 < 2 * (1 - w) - w / (I.card : ℚ))
    (hmis : 0 < mismatchMass I u color clone) :
    cloneScore I u v w color color < cloneScore I u v w color clone := by
  exact SpeciesSplit.clone_alignment_strict I u v w color clone hw hm hgap hmis

theorem default_alignment (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (hm : 1 ≤ (I.card : ℚ)) :
    cloneScore I u v (1 / 2) color color ≤ cloneScore I u v (1 / 2) color clone := by
  exact SpeciesSplit.default_alignment I u v color clone hm

theorem proper_of_positive_cut (I : Finset ι) (u v : ι → α)
    (color : α → Bool) (h : 0 < cutMass I u v color) : Proper color := by
  exact SpeciesSplit.proper_of_positive_cut I u v color h

theorem proper_sum_lift (color : α → Bool) (h : Proper color) :
    Proper (Sum.elim color color : α ⊕ α → Bool) := by
  exact SpeciesSplit.proper_sum_lift color h

theorem default_reduction (I : Finset ι) (u v : ι → α) (K : ℚ)
    (hm : 1 ≤ (I.card : ℚ)) (hK : 0 < K) :
    (∃ color : α → Bool, K ≤ cutMass I u v color) ↔
      ∃ color clone : α → Bool, Proper (Sum.elim color clone : α ⊕ α → Bool) ∧
        cloneScore I u v (1 / 2) color clone ≤
          ((I.card : ℚ) - K) / (2 * (I.card : ℚ)) := by
  exact SpeciesSplit.default_reduction I u v K hm hK

theorem cut_capacity_nonnegative (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (hS : NegativeCover I u v weight S)
    (e : ι) (he : e ∈ I) (hu : u e ∉ S) (hv : v e ∉ S) : 0 ≤ weight e := by
  exact SpeciesSplit.cut_capacity_nonnegative I u v weight S hS e he hu hv

theorem residual_score_identity (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins color : α → Bool) (h : Agrees S color pins) :
    graphScore I u v weight color = residualScore I u v weight S pins color := by
  exact SpeciesSplit.residual_score_identity I u v weight S pins color h

theorem unary_shift (a b : ℚ) (color : Bool) :
    (if color then b else a) =
      min a b + (if color then b - min a b else a - min a b) ∧
      0 ≤ a - min a b ∧ 0 ≤ b - min a b := by
  exact SpeciesSplit.unary_shift a b color

theorem conditional_minimum_lifts (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins best : α → Bool)
    (hb : Agrees S best pins)
    (hmin : ∀ color, Agrees S color pins →
      residualScore I u v weight S pins best ≤ residualScore I u v weight S pins color) :
    ∀ color, Agrees S color pins →
      graphScore I u v weight best ≤ graphScore I u v weight color := by
  exact SpeciesSplit.conditional_minimum_lifts I u v weight S pins best hb hmin

end SpeciesSplitChallenge
