import Mathlib

open scoped BigOperators
open Classical

noncomputable section

namespace LikelihoodNJ

abbrev Dist (α : Type*) := α → α → ℝ
abbrev Weight (α : Type*) := α → α → α → α → ℝ

def contrast {α : Type*} (d : Dist α) : Weight α :=
  fun a b c e => (d a c + d a e + d b c + d b e)/2 - d a b - d c e

def affine {α : Type*} (d : Dist α) (s : ℝ) : Weight α :=
  fun a b c e => 1/3 + s * contrast d a b c e

def totalDist {α : Type*} (X : Finset α) (d : Dist α) : ℝ :=
  (∑ a ∈ X, ∑ b ∈ X, d a b)/2

def njScore {α : Type*} (X : Finset α) (d : Dist α) (a b : α) : ℝ :=
  ((X.card : ℝ)-2)*d a b - (∑ c ∈ X, d a c) - (∑ c ∈ X, d b c)

def quartScore {α : Type*} [DecidableEq α] (X : Finset α)
    (w : Weight α) (a b : α) : ℝ :=
  let R := (X.erase a).erase b
  (∑ c ∈ R, ∑ e ∈ R.erase c, w a b c e)/2

def meanMerge {α : Type*} (w : Weight α) (a b : α) : Weight (Option α) :=
  fun i j k l =>
    let z := fun x => w (i.getD x) (j.getD x) (k.getD x) (l.getD x)
    (z a + z b)/2

def reducedDist {α : Type*} (d : Dist α) (a b : α) : Dist (Option α)
  | some i, some j => d i j
  | none, some x => (d a x + d b x - d a b)/2
  | some x, none => (d a x + d b x - d a b)/2
  | none, none => 0

def fourDistinct {α : Type*} (i j k l : α) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

def avoidance {k : ℕ} (sizes : Fin k → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), sizes i * sizes j

def supportAgrees (target : Bool) (ε support : ℝ) : Prop :=
  if target then 1-ε ≤ support ∧ support ≤ 1 else 0 ≤ support ∧ support ≤ ε

abbrev Pattern := Fin 4 → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def correlation (p : Pattern → ℝ) (i j : Fin 4) : ℝ :=
  ∑ x, p x * sign (x i) * sign (x j)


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
    {δ : ℝ} (hδ : 0 < δ)
    (hTrue : δ ≤ correlation p 0 1 * correlation p 2 3 -
      correlation p 0 3 * correlation p 1 2)
    (hRival : correlation q 0 1 * correlation q 2 3 =
      correlation q 0 3 * correlation q 1 2) :
    δ/4 ≤ ∑ x, |p x-q x| := by
  sorry

end LikelihoodNJ
