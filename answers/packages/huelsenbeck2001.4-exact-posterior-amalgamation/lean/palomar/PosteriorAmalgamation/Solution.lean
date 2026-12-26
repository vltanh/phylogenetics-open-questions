import PosteriorAmalgamation.Main

noncomputable section

open scoped BigOperators Classical
open PosteriorAmalgamation PosteriorAmalgamation.Tree PosteriorAmalgamation.Decor
namespace PosteriorAmalgamationChallenge

/-- Lemma 1: retained-label multiplicity. -/
theorem retained_taxon_count [DecidableEq α] [DecidableEq β] (f : α → Option β)
    (a : α) (b : β) (h : ∀ x, f x = some b ↔ x = a) (t : PosteriorAmalgamation.Tree α) :
    optionCount (prune f t) b = count t a := by
  apply PosteriorAmalgamation.Tree.prune_count <;> assumption

/-- Lemma 1: child swaps preserve counts. -/
theorem child_swap_counts [DecidableEq α] {s t : PosteriorAmalgamation.Tree α} (h : Same s t) (a : α) :
    count s a = count t a := by
  apply PosteriorAmalgamation.Tree.Same.count_eq <;> assumption

/-- Lemma 1: decomposition up to child orientation. -/
theorem coordinate_decomposition (t : PosteriorAmalgamation.Tree (C ⊕ A)) :
    PosteriorAmalgamation.Tree.Same (decompose t).decode t := by
  apply PosteriorAmalgamation.decompose_same <;> assumption

/-- Lemma 1: decomposition computes restriction. -/
theorem induced_core (t : PosteriorAmalgamation.Tree (C ⊕ A)) :
    PosteriorAmalgamation.Tree.prune (fun x => match x with | Sum.inl c => some c | Sum.inr _ => none) t =
      (decompose t).core := by
  apply PosteriorAmalgamation.decompose_core <;> assumption

/-- Theorem 2: literal pruning of a simultaneous lift. -/
theorem sunflower_gluing [DecidableEq ι] (xs : List ι) (hn : xs.Nodup)
    {t : PosteriorAmalgamation.Tree C} (d : ι → Decor (PosteriorAmalgamation.Tree A) t) (i : ι) (hi : i ∈ xs) :
    PosteriorAmalgamation.Tree.prune (keep i)
      (decode Sum.inl (fun z => z.2.map (fun a => Sum.inr (z.1,a))) (assemble xs d)) =
      some (decode Sum.inl (PosteriorAmalgamation.Tree.map Sum.inr) (d i)) := by
  apply PosteriorAmalgamation.Decor.sunflower_gluing <;> assumption

/-- Theorem 2: latent-core law normalization. -/
theorem sampler_normalization {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    (r : S → ℝ) (a : I → S → A → ℝ)
    (hr : ∑ s, r s = 1) (ha : ∀ i s, ∑ x, a i s x = 1) :
    (∑ s, ∑ f : I → A, r s * ∏ i, a i s (f i)) = 1 := by
  apply PosteriorAmalgamation.coupling_total <;> assumption

/-- Theorem 2: distribution of actual tree restrictions. -/
theorem actual_tree_marginals {I S K C A : Type*}
    [Fintype I] [Fintype S] [Fintype K] [DecidableEq I]
    (xs : List I) (hn : xs.Nodup) (i : I) (hi : i ∈ xs)
    (t : S → PosteriorAmalgamation.Tree C) (d : (s : S) → I → K → Decor (PosteriorAmalgamation.Tree A) (t s))
    (r : S → ℝ) (a : I → S → K → ℝ)
    (ha : ∀ i s, ∑ x, a i s x = 1) (u : PosteriorAmalgamation.Tree (C ⊕ A)) :
    (∑ s, ∑ f : I → K,
      if PosteriorAmalgamation.Tree.prune (Decor.keep i)
          (Decor.decode Sum.inl (fun z => z.2.map (fun x => Sum.inr (z.1,x)))
            (Decor.assemble xs (fun j => d s j (f j)))) = some u
      then r s * ∏ j, a j s (f j) else 0) =
    ∑ s, ∑ x : K,
      if Decor.decode Sum.inl (PosteriorAmalgamation.Tree.map Sum.inr) (d s i x) = u
      then r s * a i s x else 0 := by
  apply PosteriorAmalgamation.sampler_tree_marginal <;> assumption

/-- Theorem 3: actual KL objective. -/
theorem ordinary_kl {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : Probability p) (hq : Probability q) :
    entropy p q = ∑ x, p x * (Real.log (p x) - Real.log (q x)) := by
  apply PosteriorAmalgamation.entropy_eq_KL <;> assumption

/-- Corollary 4: normalized common-core barycenter. -/
theorem core_probability {I S : Type*} [Fintype I] [Fintype S]
    {w : I → ℝ} {p : I → S → ℝ} (hw : Probability w)
    (hp : ∀ i, Probability (p i)) : Probability (barycenter w p) := by
  apply PosteriorAmalgamation.barycenter_probability <;> assumption

/-- Theorem 3: full gap identity. -/
theorem exact_gap {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a b : I → S → A → ℝ} {r : S → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (hr : ∀ s, 0 ≤ r s)
    (ha : ∀ i s, Probability (a i s)) (hb : ∀ i s, Probability (b i s))
    (hs : Dominates r (barycenter w p))
    (hc : ∀ i s, 0 < p i s → Dominates (b i s) (a i s)) :
    loss w p a r b = js w p + entropy (barycenter w p) r + conditionalGap w p a b := by
  apply PosteriorAmalgamation.loss_decomposition <;> assumption

/-- Corollary 4: sharp lower bound. -/
theorem sharp_lower_bound {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a b : I → S → A → ℝ} {r : S → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (hr : ∀ s, 0 ≤ r s)
    (ha : ∀ i s, Probability (a i s)) (hb : ∀ i s, Probability (b i s))
    (hs : Dominates r (barycenter w p))
    (hc : ∀ i s, 0 < p i s → Dominates (b i s) (a i s)) :
    js w p ≤ loss w p a r b := by
  apply PosteriorAmalgamation.loss_lower_bound <;> assumption

/-- Corollary 4: attaining conditional law. -/
theorem attainment {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a : I → S → A → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (ha : ∀ i s, Probability (a i s)) :
    loss w p a (barycenter w p) a = js w p := by
  apply PosteriorAmalgamation.loss_attained <;> assumption

/-- Corollary 4: all minimizers. -/
theorem all_optimal_marginals {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a b : I → S → A → ℝ} {r : S → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (hr : ∀ s, 0 ≤ r s)
    (ha : ∀ i s, Probability (a i s)) (hb : ∀ i s, Probability (b i s))
    (hs : Dominates r (barycenter w p))
    (hc : ∀ i s, 0 < p i s → Dominates (b i s) (a i s)) :
    loss w p a r b = js w p ↔
      r = barycenter w p ∧ ∀ i s, 0 < p i s → a i s = b i s := by
  apply PosteriorAmalgamation.loss_eq_iff <;> assumption

/-- Corollary 4: zero-discrepancy criterion. -/
theorem exact_compatibility {I S : Type*} [Fintype I] [Fintype S]
    {w : I → ℝ} {p : I → S → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i s, 0 ≤ p i s) :
    js w p = 0 ↔ ∀ i, p i = barycenter w p := by
  apply PosteriorAmalgamation.js_zero_iff <;> assumption

end PosteriorAmalgamationChallenge
