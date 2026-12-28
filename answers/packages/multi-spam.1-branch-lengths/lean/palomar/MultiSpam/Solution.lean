import MultiSpam.Main

open scoped BigOperators
open Classical

noncomputable section

namespace MultiSpamChallenge

open MultiSpam

theorem nonisolated_cut {V : Type*} [Finite V] (G : SimpleGraph V)
    (hne : ∀ a, ∃ b, G.Adj a b) :
    ∃ c : V → Bool, ∀ a, ∃ b, G.Adj a b ∧ c a ≠ c b := by
  exact MultiSpam.nonisolated_cut G hne

theorem complete_fiber_iff {V S : Type*} [Finite V] [Nonempty V]
    (s : S → S → ℤ) (minimum t : ℤ) (R : V → V → ℤ)
    (hR : ∀ a b, R a b = R b a) (hs : ∀ x y, s x y = s y x)
    (lower : ∀ x y, minimum ≤ s x y)
    (u v : S) (huv : u ≠ v) (attains : s u v = minimum) :
    completeFiber s t R ↔ safeMargin minimum t R := by
  exact MultiSpam.complete_fiber_iff s minimum t R hR hs lower u v huv attains

theorem score_symmetric (x y : Base) : score x y = score y x := by
  exact MultiSpam.score_symmetric x y

theorem score_bounds (x y : Base) : -125 ≤ score x y ∧ score x y ≤ 100 := by
  exact MultiSpam.score_bounds x y

theorem dna_complete_fiber {V : Type*} [Finite V] [Nonempty V]
    (t : ℤ) (R : V → V → ℤ) (hR : ∀ a b, R a b = R b a) :
    completeFiber score t R ↔ safeMargin (-125) t R := by
  exact MultiSpam.dna_complete_fiber t R hR

theorem maximal_rest_rule {V S Y : Type*} (s : S → S → ℤ) (t : ℤ)
    (R : Y → V → V → ℤ) (B : Y → Prop)
    (safe : ∀ y, B y → ∀ z, accepts s t (R y) z) :
    ∀ y, B y → completeFiber s t (R y) := by
  exact MultiSpam.maximal_rest_rule s t R B safe

theorem iid_weight_nonneg {I X : Type*} [Fintype I]
    (p : X → ℝ) (hp : ∀ z, 0 ≤ p z) (x : I → X) : 0 ≤ iidWeight p x := by
  exact MultiSpam.iid_weight_nonneg p hp x

theorem iid_weight_total {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) : ∑ x : I → X, iidWeight p x = 1 := by
  exact MultiSpam.iid_weight_total p hp

theorem iid_weight_split {I X : Type*} [Fintype I] (p : X → ℝ)
    (x : I → X) (i : I) :
    iidWeight p x = p (x i) * iidWeight p (fun j : {j // j ≠ i} => x j) := by
  exact MultiSpam.iid_weight_split p x i

theorem coordinate_sum_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (i : I) (B : ({j : I // j ≠ i} → X) → Prop) (φ : X → ℝ) :
    rawMean (I := I) p (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * (∑ y : {j : I // j ≠ i} → X, iidWeight p y * indicator (B y)) := by
  exact MultiSpam.coordinate_sum_factor p i B φ

theorem coordinate_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) (i : I)
    (B : ({j : I // j ≠ i} → X) → Prop) (φ : X → ℝ) :
    rawMean (I := I) p (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * rawMean (I := I) p (fun x => indicator (B (fun j => x j))) := by
  exact MultiSpam.coordinate_factor p hp i B φ

theorem selected_coordinate_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) (i : I)
    (A : (I → X) → Prop) (B : ({j : I // j ≠ i} → X) → Prop)
    (hBA : ∀ x, B (fun j => x j) → A x) (φ : X → ℝ) :
    selectedMean p A (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * selectedMean p A (fun x => indicator (B (fun j => x j))) := by
  exact MultiSpam.selected_coordinate_factor p hp i A B hBA φ

theorem selected_mean_sum {I X J : Type*} [Fintype I] [Fintype X] [Fintype J]
    (p : X → ℝ) (A : (I → X) → Prop) (f : J → (I → X) → ℝ) :
    selectedMean p A (fun x => ∑ j, f j x) = ∑ j, selectedMean p A (f j) := by
  exact MultiSpam.selected_mean_sum p A f

theorem block_score_split {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (offset : V → V → ℤ) (x : I → V → S) (i : I) (a b : V) :
    blockScore s offset x a b = remainder s offset x i a b + s (x i a) (x i b) := by
  exact MultiSpam.block_score_split s offset x i a b

theorem remainder_symmetric {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (hs : ∀ a b, s a b = s b a)
    (offset : V → V → ℤ) (ho : ∀ a b, offset a b = offset b a)
    (x : I → V → S) (i : I) (a b : V) :
    remainder s offset x i a b = remainder s offset x i b a := by
  exact MultiSpam.remainder_symmetric s hs offset ho x i a b

theorem keep_implies_acceptance {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (x : I → V → S) (i : I) :
    keep s minimum t offset x i → blockAccepts s t offset x := by
  exact MultiSpam.keep_implies_acceptance s minimum t lower offset x i

theorem selected_keep_coordinate {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (i : I) (φ : (V → S) → ℝ) :
    selectedMean (I := I) p (blockAccepts s t offset)
      (fun x => indicator (keep s minimum t offset x i) * φ (x i)) =
    siteMean p φ * selectedMean (I := I) p (blockAccepts s t offset)
      (fun x => indicator (keep s minimum t offset x i)) := by
  exact MultiSpam.selected_keep_coordinate s minimum t lower offset p hp i φ

theorem selected_keep_pooled {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (φ : (V → S) → ℝ) :
    selectedMean (I := I) p (blockAccepts s t offset) (retained (keep s minimum t offset) φ) =
      siteMean p φ * selectedMean (I := I) p (blockAccepts s t offset)
        (retained (keep s minimum t offset) (fun _ => 1)) := by
  exact MultiSpam.selected_keep_pooled s minimum t lower offset p hp φ

theorem pooled_recovery {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (φ : (V → S) → ℝ)
    (hden : selectedMean (I := I) p (blockAccepts s t offset)
      (retained (keep s minimum t offset) (fun _ => 1)) ≠ 0) :
    selectedMean (I := I) p (blockAccepts s t offset) (retained (keep s minimum t offset) φ) /
      selectedMean (I := I) p (blockAccepts s t offset)
        (retained (keep s minimum t offset) (fun _ => 1)) = siteMean p φ := by
  exact MultiSpam.pooled_recovery s minimum t lower offset p hp φ hden

theorem block_score_replace {I V S : Type*} [Fintype I] [DecidableEq I]
    (s : S → S → ℤ) (offset : V → V → ℤ) (x : I → V → S)
    (i : I) (z : V → S) (a b : V) :
    blockScore s offset (Function.update x i z) a b =
      remainder s offset x i a b + s (z a) (z b) := by
  exact MultiSpam.block_score_replace s offset x i z a b

theorem block_accepts_replace {I V S : Type*} [Fintype I] [DecidableEq I]
    (s : S → S → ℤ) (t : ℤ) (offset : V → V → ℤ)
    (x : I → V → S) (i : I) (z : V → S) :
    blockAccepts s t offset (Function.update x i z) ↔
      accepts s t (remainder s offset x i) z := by
  exact MultiSpam.block_accepts_replace s t offset x i z

theorem keep_iff_all_replacements {I V S : Type*}
    [Fintype I] [Fintype V] [Nonempty V] [DecidableEq I]
    (s : S → S → ℤ) (minimum t : ℤ)
    (hs : ∀ a b, s a b = s b a) (lower : ∀ a b, minimum ≤ s a b)
    (u v : S) (huv : u ≠ v) (attains : s u v = minimum)
    (offset : V → V → ℤ) (ho : ∀ a b, offset a b = offset b a)
    (x : I → V → S) (i : I) :
    keep s minimum t offset x i ↔
      ∀ z, blockAccepts s t offset (Function.update x i z) := by
  exact MultiSpam.keep_iff_all_replacements s minimum t hs lower u v huv attains offset ho x i

theorem dna_safe_rest_exists_iff {V : Type*} [Nontrivial V]
    (n : ℕ) (t c : ℤ) :
    (∃ x : Fin n → V → Base,
      safeMargin (-125) t (fun a b => c + ∑ j, score (x j a) (x j b))) ↔
      t + 125 ≤ c + 100 * n := by
  exact MultiSpam.dna_safe_rest_exists_iff n t c

theorem dna_three_columns_sharp {V : Type*} [Nontrivial V] (n : ℕ) :
    (∃ x : Fin n → V → Base,
      safeMargin (-125) 1 (fun a b => ∑ j, score (x j a) (x j b))) ↔ 2 ≤ n := by
  exact MultiSpam.dna_three_columns_sharp n

theorem all_high_margin_columns_kept {I V : Type*} [Fintype I]
    (t : ℤ) (offset : V → V → ℤ) (x : I → V → Base)
    (a : V) (ha : ∀ b, b ≠ a → t + 225 ≤ blockScore score offset x a b) :
    ∀ i, keep score (-125) t offset x i := by
  exact MultiSpam.all_high_margin_columns_kept t offset x a ha

theorem jc_inverse (length : ℝ) : jcInverse (jcMismatch length) = length := by
  exact MultiSpam.jc_inverse length

theorem retained_jc_distance {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (a b : V) (length : ℝ) (hJC : siteMean p (mismatch a b) = jcMismatch length)
    (hden : selectedMean (I := I) p (blockAccepts s t offset)
      (retained (keep s minimum t offset) (fun _ => 1)) ≠ 0) :
    jcInverse (selectedMean (I := I) p (blockAccepts s t offset)
      (retained (keep s minimum t offset) (mismatch a b)) /
      selectedMean (I := I) p (blockAccepts s t offset)
        (retained (keep s minimum t offset) (fun _ => 1))) = length := by
  exact MultiSpam.retained_jc_distance s minimum t lower offset p hp a b length hJC hden

theorem quartet_branch_inverse (a b c d e : ℝ) :
    recoverQuartet (quartetDistances a b c d e) = ![a, b, c, d, e] := by
  exact MultiSpam.quartet_branch_inverse a b c d e

theorem quartet_branch_identifiable (a b c d e a' b' c' d' e' : ℝ)
    (h : quartetDistances a b c d e = quartetDistances a' b' c' d' e') :
    ![a, b, c, d, e] = ![a', b', c', d', e'] := by
  exact MultiSpam.quartet_branch_identifiable a b c d e a' b' c' d' e' h

end MultiSpamChallenge
end
