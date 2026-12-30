module

public import AugistLikelihood.Species

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

lemma rational_zero : RationalValue 0 := ⟨0, by simp⟩

lemma rational_one : RationalValue 1 := ⟨1, by simp⟩

lemma rational_mul {x y : ℝ} (hx : RationalValue x) (hy : RationalValue y) :
    RationalValue (x * y) := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  exact ⟨q*r, by simp⟩

lemma rational_div {x y : ℝ} (hx : RationalValue x) (hy : RationalValue y) :
    RationalValue (x / y) := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  exact ⟨q/r, by simp⟩

lemma rational_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a, RationalValue (f a)) : RationalValue (∑ a ∈ s, f a) := by
  choose q hq using hf
  exact ⟨∑ a ∈ s, q a, by simp [hq]⟩

variable {N : Type*} [DecidableEq N]

private lemma rational_path (parent : Parent N) (n : ℕ) (a : Finset N)
    (f : Finset N → ℝ) (hf : ∀ b, RationalValue (f b)) :
    RationalValue (pathValue parent n a f) := by
  induction n generalizing a with
  | zero => exact hf a
  | succ n ih =>
    rw [pathValue]
    refine rational_div (rational_sum _ _ fun p => ?_) ⟨pairs a.card, by simp⟩
    cases merge parent a p with
    | some c => exact ih c
    | none => exact rational_zero

private lemma rational_wait (parent : Parent N) (x : ℝ) (a : Finset N)
    (f : Finset N → ℝ) (hx : RationalValue x) (hf : ∀ b, RationalValue (f b)) :
    RationalValue (waitValue parent x a f) := by
  obtain ⟨q,rfl⟩ := hx
  exact rational_sum _ _ fun j => rational_mul (countRational _ _ q) (rational_path _ _ _ _ hf)

private lemma rational_enter (parent : Parent N) (tree : Population N)
    (ht : validRetention RationalValue tree)
    (f : Finset N → ℝ) (hf : ∀ b, RationalValue (f b)) :
    RationalValue (enterValue parent tree f) := by
  induction tree generalizing f with
  | tip a => exact hf a
  | split l r x y ihl ihr =>
    rw [validRetention] at ht
    exact ihl ht.1 _ fun a => rational_wait _ _ a _ ht.2.2.1 fun b =>
      ihr ht.2.1 _ fun c => rational_wait _ _ c _ ht.2.2.2 fun d => hf _

/-- `thm:gene` Rationality of the rooted gene topology likelihood for rational retentions. -/
theorem topologyRational (parent : Parent N) (root : N) (tree : Population N)
    (ht : validRetention RationalValue tree) :
    RationalValue (geneProbability parent root tree) := by
  refine rational_enter _ _ ht _ fun a => rational_wait _ _ a _ rational_zero fun b => ?_
  unfold atom
  split
  · exact rational_one
  · exact rational_zero

end AugistLikelihood
