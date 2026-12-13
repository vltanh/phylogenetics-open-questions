import Mathlib

open scoped BigOperators
open Classical

noncomputable section

namespace MultiSpam

-- BEGIN DEFINITIONS
inductive Base where
  | A | C | G | T
  deriving DecidableEq, Fintype

def score : Base → Base → ℤ
  | .A, .A => 91 | .A, .C => -114 | .A, .G => -31 | .A, .T => -123
  | .C, .A => -114 | .C, .C => 100 | .C, .G => -125 | .C, .T => -31
  | .G, .A => -31 | .G, .C => -125 | .G, .G => 100 | .G, .T => -114
  | .T, .A => -123 | .T, .C => -31 | .T, .G => -114 | .T, .T => 91

def accepts {V S : Type*} (s : S → S → ℤ) (t : ℤ)
    (R : V → V → ℤ) (z : V → S) : Prop :=
  ∃ a, ∀ b, b ≠ a → t ≤ R a b + s (z a) (z b)

def completeFiber {V S : Type*} (s : S → S → ℤ) (t : ℤ)
    (R : V → V → ℤ) : Prop := ∀ z, accepts s t R z

def safeMargin {V : Type*} (minimum t : ℤ) (R : V → V → ℤ) : Prop :=
  ∃ a, ∀ b, b ≠ a → t - minimum ≤ R a b

def failureGraph {V : Type*} (minimum t : ℤ) (R : V → V → ℤ)
    (hR : ∀ a b, R a b = R b a) : SimpleGraph V where
  Adj a b := a ≠ b ∧ R a b < t - minimum
  symm := by
    constructor
    intro a b h
    exact ⟨Ne.symm h.1, by simpa only [hR b a] using h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def blockScore {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (offset : V → V → ℤ) (x : I → V → S) (a b : V) : ℤ :=
  offset a b + ∑ i, s (x i a) (x i b)

def remainder {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (offset : V → V → ℤ) (x : I → V → S) (i : I) (a b : V) : ℤ :=
  offset a b + ∑ j : {j // j ≠ i}, s (x j a) (x j b)

def blockAccepts {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (t : ℤ) (offset : V → V → ℤ) (x : I → V → S) : Prop :=
  ∃ a, ∀ b, b ≠ a → t ≤ blockScore s offset x a b

def keep {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (minimum t : ℤ) (offset : V → V → ℤ) (x : I → V → S) (i : I) : Prop :=
  safeMargin minimum t (remainder s offset x i)

def iidWeight {I X : Type*} [Fintype I] (p : X → ℝ) (x : I → X) : ℝ :=
  ∏ i, p (x i)

def rawMean {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (f : (I → X) → ℝ) : ℝ := ∑ x, iidWeight p x * f x

def selectedMean {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (A : (I → X) → Prop) (f : (I → X) → ℝ) : ℝ :=
  (∑ x, iidWeight p x * (if A x then 1 else 0) * f x) /
    (∑ x, iidWeight p x * (if A x then 1 else 0))

def indicator (P : Prop) : ℝ := if P then 1 else 0

def retained {I X : Type*} [Fintype I] (K : (I → X) → I → Prop)
    (φ : X → ℝ) (x : I → X) : ℝ := ∑ i, indicator (K x i) * φ (x i)

def siteMean {X : Type*} [Fintype X] (p φ : X → ℝ) : ℝ := ∑ z, p z * φ z

def mismatch {V S : Type*} (a b : V) (z : V → S) : ℝ := indicator (z a ≠ z b)

def jcMismatch (length : ℝ) : ℝ := (3 / 4 : ℝ) * (1 - Real.exp (-4 * length / 3))

def jcInverse (q : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log (1 - 4 * q / 3)

def quartetDistances (a b c d e : ℝ) : Fin 6 → ℝ :=
  ![a + b, a + e + c, a + e + d, b + e + c, b + e + d, c + d]

def recoverQuartet (D : Fin 6 → ℝ) : Fin 5 → ℝ :=
  ![(D 0 + D 1 - D 3) / 2,
    (D 0 + D 3 - D 1) / 2,
    (D 5 + D 1 - D 2) / 2,
    (D 5 + D 2 - D 1) / 2,
    (D 1 + D 4 - D 0 - D 5) / 2]
-- END DEFINITIONS

end MultiSpam

namespace MultiSpamChallenge

open MultiSpam

theorem nonisolated_cut {V : Type*} [Finite V] (G : SimpleGraph V)
    (hne : ∀ a, ∃ b, G.Adj a b) :
    ∃ c : V → Bool, ∀ a, ∃ b, G.Adj a b ∧ c a ≠ c b := by
  sorry

theorem complete_fiber_iff {V S : Type*} [Finite V] [Nonempty V]
    (s : S → S → ℤ) (minimum t : ℤ) (R : V → V → ℤ)
    (hR : ∀ a b, R a b = R b a) (hs : ∀ x y, s x y = s y x)
    (lower : ∀ x y, minimum ≤ s x y)
    (u v : S) (huv : u ≠ v) (attains : s u v = minimum) :
    completeFiber s t R ↔ safeMargin minimum t R := by
  sorry

theorem score_symmetric (x y : Base) : score x y = score y x := by
  sorry

theorem score_bounds (x y : Base) : -125 ≤ score x y ∧ score x y ≤ 100 := by
  sorry

theorem dna_complete_fiber {V : Type*} [Finite V] [Nonempty V]
    (t : ℤ) (R : V → V → ℤ) (hR : ∀ a b, R a b = R b a) :
    completeFiber score t R ↔ safeMargin (-125) t R := by
  sorry

theorem maximal_rest_rule {V S Y : Type*} (s : S → S → ℤ) (t : ℤ)
    (R : Y → V → V → ℤ) (B : Y → Prop)
    (safe : ∀ y, B y → ∀ z, accepts s t (R y) z) :
    ∀ y, B y → completeFiber s t (R y) := by
  sorry

theorem iid_weight_nonneg {I X : Type*} [Fintype I]
    (p : X → ℝ) (hp : ∀ z, 0 ≤ p z) (x : I → X) : 0 ≤ iidWeight p x := by
  sorry

theorem iid_weight_total {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) : ∑ x : I → X, iidWeight p x = 1 := by
  sorry

theorem iid_weight_split {I X : Type*} [Fintype I] (p : X → ℝ)
    (x : I → X) (i : I) :
    iidWeight p x = p (x i) * iidWeight p (fun j : {j // j ≠ i} => x j) := by
  sorry

theorem coordinate_sum_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (i : I) (B : ({j : I // j ≠ i} → X) → Prop) (φ : X → ℝ) :
    rawMean (I := I) p (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * (∑ y : {j : I // j ≠ i} → X, iidWeight p y * indicator (B y)) := by
  sorry

theorem coordinate_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) (i : I)
    (B : ({j : I // j ≠ i} → X) → Prop) (φ : X → ℝ) :
    rawMean (I := I) p (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * rawMean (I := I) p (fun x => indicator (B (fun j => x j))) := by
  sorry

theorem selected_coordinate_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) (i : I)
    (A : (I → X) → Prop) (B : ({j : I // j ≠ i} → X) → Prop)
    (hBA : ∀ x, B (fun j => x j) → A x) (φ : X → ℝ) :
    selectedMean p A (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * selectedMean p A (fun x => indicator (B (fun j => x j))) := by
  sorry

theorem selected_mean_sum {I X J : Type*} [Fintype I] [Fintype X] [Fintype J]
    (p : X → ℝ) (A : (I → X) → Prop) (f : J → (I → X) → ℝ) :
    selectedMean p A (fun x => ∑ j, f j x) = ∑ j, selectedMean p A (f j) := by
  sorry

theorem block_score_split {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (offset : V → V → ℤ) (x : I → V → S) (i : I) (a b : V) :
    blockScore s offset x a b = remainder s offset x i a b + s (x i a) (x i b) := by
  sorry

theorem remainder_symmetric {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (hs : ∀ a b, s a b = s b a)
    (offset : V → V → ℤ) (ho : ∀ a b, offset a b = offset b a)
    (x : I → V → S) (i : I) (a b : V) :
    remainder s offset x i a b = remainder s offset x i b a := by
  sorry

theorem keep_implies_acceptance {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (x : I → V → S) (i : I) :
    keep s minimum t offset x i → blockAccepts s t offset x := by
  sorry

theorem selected_keep_coordinate {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (i : I) (φ : (V → S) → ℝ) :
    selectedMean (I := I) p (blockAccepts s t offset)
      (fun x => indicator (keep s minimum t offset x i) * φ (x i)) =
    siteMean p φ * selectedMean (I := I) p (blockAccepts s t offset)
      (fun x => indicator (keep s minimum t offset x i)) := by
  sorry

theorem selected_keep_pooled {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (φ : (V → S) → ℝ) :
    selectedMean (I := I) p (blockAccepts s t offset) (retained (keep s minimum t offset) φ) =
      siteMean p φ * selectedMean (I := I) p (blockAccepts s t offset)
        (retained (keep s minimum t offset) (fun _ => 1)) := by
  sorry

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
  sorry

theorem block_score_replace {I V S : Type*} [Fintype I] [DecidableEq I]
    (s : S → S → ℤ) (offset : V → V → ℤ) (x : I → V → S)
    (i : I) (z : V → S) (a b : V) :
    blockScore s offset (Function.update x i z) a b =
      remainder s offset x i a b + s (z a) (z b) := by
  sorry

theorem block_accepts_replace {I V S : Type*} [Fintype I] [DecidableEq I]
    (s : S → S → ℤ) (t : ℤ) (offset : V → V → ℤ)
    (x : I → V → S) (i : I) (z : V → S) :
    blockAccepts s t offset (Function.update x i z) ↔
      accepts s t (remainder s offset x i) z := by
  sorry

theorem keep_iff_all_replacements {I V S : Type*}
    [Fintype I] [Fintype V] [Nonempty V] [DecidableEq I]
    (s : S → S → ℤ) (minimum t : ℤ)
    (hs : ∀ a b, s a b = s b a) (lower : ∀ a b, minimum ≤ s a b)
    (u v : S) (huv : u ≠ v) (attains : s u v = minimum)
    (offset : V → V → ℤ) (ho : ∀ a b, offset a b = offset b a)
    (x : I → V → S) (i : I) :
    keep s minimum t offset x i ↔
      ∀ z, blockAccepts s t offset (Function.update x i z) := by
  sorry

theorem dna_safe_rest_exists_iff {V : Type*} [Nontrivial V]
    (n : ℕ) (t c : ℤ) :
    (∃ x : Fin n → V → Base,
      safeMargin (-125) t (fun a b => c + ∑ j, score (x j a) (x j b))) ↔
      t + 125 ≤ c + 100 * n := by
  sorry

theorem dna_three_columns_sharp {V : Type*} [Nontrivial V] (n : ℕ) :
    (∃ x : Fin n → V → Base,
      safeMargin (-125) 1 (fun a b => ∑ j, score (x j a) (x j b))) ↔ 2 ≤ n := by
  sorry

theorem all_high_margin_columns_kept {I V : Type*} [Fintype I]
    (t : ℤ) (offset : V → V → ℤ) (x : I → V → Base)
    (a : V) (ha : ∀ b, b ≠ a → t + 225 ≤ blockScore score offset x a b) :
    ∀ i, keep score (-125) t offset x i := by
  sorry

theorem jc_inverse (length : ℝ) : jcInverse (jcMismatch length) = length := by
  sorry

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
  sorry

theorem quartet_branch_inverse (a b c d e : ℝ) :
    recoverQuartet (quartetDistances a b c d e) = ![a, b, c, d, e] := by
  sorry

theorem quartet_branch_identifiable (a b c d e a' b' c' d' e' : ℝ)
    (h : quartetDistances a b c d e = quartetDistances a' b' c' d' e') :
    ![a, b, c, d, e] = ![a', b', c', d', e'] := by
  sorry

end MultiSpamChallenge
end
