module

public import LikelihoodNJ.Defs

set_option autoImplicit false

public section

namespace LikelihoodNJ

open scoped BigOperators
open Classical

theorem distance_score_identity
    {α : Type*} [DecidableEq α] (X : Finset α) (d : Dist α)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    {a b : α} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    quartScore X (contrast d) a b =
      -((X.card : ℝ)-1)/2 * njScore X d a b - totalDist X d := by
  sorry

theorem distance_merge_identity
    {α : Type*} (d : Dist α) (hs : ∀ a b, d a b = d b a)
    (a b : α) {i j k l : Option α} (h : fourDistinct i j k l) :
    contrast (reducedDist d a b) i j k l =
      meanMerge (contrast d) a b i j k l := by
  sorry

theorem gap_from_nonempty_components
    {k : ℕ} (hk : 2 ≤ k) (sizes : Fin k → ℕ) (hpos : ∀ j, 0 < sizes j) :
    (∑ j, sizes j)-1 ≤ avoidance sizes := by
  sorry

theorem robust_stage
    (m : ℕ) (hm : 4 ≤ m) {ε : ℝ} (hε : 0 ≤ ε ∧ ε < 2/(m : ℝ))
    (cherry other : Fin ((m-2).choose 2) → ℝ)
    (target : Fin ((m-2).choose 2) → Bool)
    (hcount : m-3 ≤ (Finset.univ.filter (fun i => target i = false)).card)
    (hc : ∀ i, supportAgrees true ε (cherry i))
    (ho : ∀ i, supportAgrees (target i) ε (other i)) :
    (∑ i, other i) < ∑ i, cherry i := by
  sorry

theorem averaging_preserves_support
    {ε x y : ℝ} {target : Bool}
    (hx : supportAgrees target ε x) (hy : supportAgrees target ε y) :
    supportAgrees target ε ((x+y)/2) := by
  sorry

theorem cfn_invariant_l1_separation
    (p q : Pattern → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpSum : ∑ x, p x = 1) (hqSum : ∑ x, q x = 1)
    {δ : ℝ} (_hδ : 0 < δ)
    (hTrue : δ ≤ correlation p 0 1 * correlation p 2 3 -
      correlation p 0 3 * correlation p 1 2)
    (hRival : correlation q 0 1 * correlation q 2 3 =
      correlation q 0 3 * correlation q 1 2) :
    δ/4 ≤ ∑ x, |p x-q x| := by
  sorry

end LikelihoodNJ
