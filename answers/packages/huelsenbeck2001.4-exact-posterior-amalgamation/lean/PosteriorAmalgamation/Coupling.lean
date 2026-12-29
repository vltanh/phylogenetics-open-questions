import PosteriorAmalgamation.Trees

noncomputable section
open scoped BigOperators Classical
namespace PosteriorAmalgamation

/-- Conditional independence supplies an explicit joint law, not an assumption of gluing. -/
theorem product_total {I A : Type*} [Fintype I] [Fintype A]
    (a : I → A → ℝ) (ha : ∀ i, ∑ x, a i x = 1) :
    (∑ f : I → A, ∏ i, a i (f i)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [ha]

/-- A specified coordinate of a finite independent product has its prescribed law. -/
theorem product_marginal {I A : Type*} [Fintype I] [Fintype A]
    (a : I → A → ℝ) (ha : ∀ i, ∑ x, a i x = 1) (i : I) (x : A) :
    (∑ f : I → A, if f i = x then ∏ j, a j (f j) else 0) = a i x := by
  classical
  let b : I → A → ℝ := fun j y => if j = i then (if y = x then a j y else 0) else a j y
  have hcell : ∀ f : I → A,
      (if f i = x then ∏ j, a j (f j) else 0) = ∏ j, b j (f j) := by
    intro f
    by_cases hx : f i = x
    · rw [if_pos hx]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j; simp [b, hx]
      · simp [b, hji]
    · rw [if_neg hx]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [b, hx]
  simp_rw [hcell]
  rw [← Fintype.prod_sum]
  calc
    (∏ j, ∑ y, b j y) = ∏ j : I, (if j = i then a i x else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j; simp [b]
      · simp [b, hji, ha j]
    _ = a i x := by simp

/-- Normalization of the finite latent-core sampler. -/
theorem coupling_total {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    (r : S → ℝ) (a : I → S → A → ℝ)
    (hr : ∑ s, r s = 1) (ha : ∀ i s, ∑ x, a i s x = 1) :
    (∑ s, ∑ f : I → A, r s * ∏ i, a i s (f i)) = 1 := by
  simp only [← Finset.mul_sum]
  simp_rw [product_total (fun i => a i _) (fun i => ha i _)]
  simpa using hr

/-- Exact local marginal at every core and local conditional atom. -/
theorem coupling_marginal {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    (r : S → ℝ) (a : I → S → A → ℝ)
    (ha : ∀ i s, ∑ x, a i s x = 1) (i : I) (s : S) (x : A) :
    (∑ f : I → A, if f i = x then r s * ∏ j, a j s (f j) else 0) =
      r s * a i s x := by
  classical
  calc
    _ = r s * (∑ f : I → A, if f i = x then ∏ j, a j s (f j) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      split_ifs <;> ring
    _ = _ := by rw [product_marginal (fun j => a j s) (fun j => ha j s) i x]

/-- Duplicate output atoms are aggregated; injective atom encodings are unnecessary. -/
theorem coupling_pushforward {I S A B : Type*} [Fintype I] [Fintype S] [Fintype A]
    (r : S → ℝ) (a : I → S → A → ℝ)
    (ha : ∀ i s, ∑ x, a i s x = 1) (i : I) (s : S) (g : A → B) (y : B) :
    (∑ f : I → A, if g (f i) = y then r s * ∏ j, a j s (f j) else 0) =
      ∑ x, if g x = y then r s * a i s x else 0 := by
  classical
  calc
    _ = ∑ f : I → A, ∑ x : A,
        if g x = y then (if f i = x then r s * ∏ j, a j s (f j) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      symm
      rw [Finset.sum_eq_single (f i)]
      · simp
      · intro x _ hxi
        simp [Ne.symm hxi]
      · simp
    _ = ∑ x : A, if g x = y then
        (∑ f : I → A, if f i = x then r s * ∏ j, a j s (f j) else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : g x = y <;> simp [hx]
    _ = _ := by simp_rw [coupling_marginal r a ha i s]

/-- Full finite-law bridge from actual assembled trees to their actual local tree marginals. -/
theorem sampler_tree_marginal {I S K C A : Type*}
    [Fintype I] [Fintype S] [Fintype K] [DecidableEq I]
    (xs : List I) (hn : xs.Nodup) (i : I) (hi : i ∈ xs)
    (t : S → Tree C) (d : (s : S) → I → K → Decor (Tree A) (t s))
    (r : S → ℝ) (a : I → S → K → ℝ)
    (ha : ∀ i s, ∑ x, a i s x = 1) (u : Tree (C ⊕ A)) :
    (∑ s, ∑ f : I → K,
      if Tree.prune (Decor.keep i)
          (Decor.decode Sum.inl (fun z => z.2.map (fun x => Sum.inr (z.1,x)))
            (Decor.assemble xs (fun j => d s j (f j)))) = some u
      then r s * ∏ j, a j s (f j) else 0) =
    ∑ s, ∑ x : K,
      if Decor.decode Sum.inl (Tree.map Sum.inr) (d s i x) = u
      then r s * a i s x else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ∑ f : I → K,
        if Decor.decode Sum.inl (Tree.map Sum.inr) (d s i (f i)) = u
        then r s * ∏ j, a j s (f j) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Decor.sunflower_gluing xs hn (fun j => d s j (f j)) i hi]
      simp
    _ = _ := by
      convert coupling_pushforward r a ha i s
        (fun x => Decor.decode Sum.inl (Tree.map Sum.inr) (d s i x)) u using 1
      · apply Finset.sum_congr
        · apply Finset.ext
          intro f
          simp only [Finset.mem_univ]
        · intro f _
          split_ifs <;> rfl
      · apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> rfl

end PosteriorAmalgamation
