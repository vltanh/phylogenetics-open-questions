module

public import CriticalFID.Defs

@[expose] public section

namespace CriticalFIDChallenge

open CriticalFID State

theorem transition_positive (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a b : State) :
    0 < transition x γ a b := by
  sorry

theorem transition_row_mass (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a : State) :
    transition x γ a matchColumn + transition x γ a deletion +
      transition x γ a insertion = 1 := by
  sorry

theorem flanked_path_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (path : List State) :
    pathWeight x γ path = pathWeight x γ (path.reverse.map flipState) := by
  sorry

theorem pathWeight_positive (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (path : List State) :
    0 < pathWeight x γ path := by
  sorry

theorem gap_weight_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a b : ℕ) :
    gapWeight x γ a b = gapWeight x γ b a := by
  sorry

theorem homology_weight_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ)
    (h : Matching) (n m : ℕ) :
    homologyWeight x γ h n m = homologyWeight x γ (transpose h) m n := by
  sorry

theorem normalizer_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (n m : ℕ) :
    0 < normalizer x γ n m ∧ normalizer x γ n m = normalizer x γ m n := by
  sorry

theorem fixed_length_path_mass (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (n m : ℕ) :
    let paths := (List.range (n + m + 1)).flatMap
      (wordsOver [matchColumn, deletion, insertion])
    ((paths.filter fun w => decide (consumed w = (n, m))).map
      (fun w => pathWeight x γ w / normalizer x γ n m)).sum = 1 := by
  sorry

theorem letter_factor_reversal {A : Type} (eq : A → ℝ) (p : A → A → ℝ)
    (positive : ∀ a, 0 < eq a) (balance : ∀ a b, eq a * p a b = eq b * p b a)
    (a b : A) : letterFactor eq p a b = letterFactor eq p b a := by
  sorry

theorem edge_factor_reversal {A : Type} (eq : A → ℝ) (p : A → A → ℝ)
    (positive : ∀ a, 0 < eq a) (balance : ∀ a b, eq a * p a b = eq b * p b a)
    (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (h : Matching) (n m : ℕ) (a b : A) :
    bridge x γ h n m * letterFactor eq p a b =
      bridge x γ (transpose h) m n * letterFactor eq p b a := by
  sorry

theorem nni_swap_involution (s : Attachments) : swapArms (swapArms s) = s := by
  sorry

theorem affected_bridge_cancellation (p p' s s' f r unchanged oldEdges newEdges : ℝ)
    (hp : 0 < p) (hs : 0 < s) (hf : 0 < f)
    (hu : 0 < unchanged) (ho : 0 < oldEdges) (hn : 0 < newEdges) :
    fullRatio p p' s s' f r unchanged oldEdges newEdges = (p' * s' * r)/(p*s*f) := by
  sorry

end CriticalFIDChallenge
