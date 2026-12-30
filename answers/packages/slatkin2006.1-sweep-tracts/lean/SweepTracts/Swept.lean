module

public import SweepTracts.First

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

omit [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I] in
theorem ancestor_append (r s : List (A → I)) (x : I → A) (a : A) :
    ancestor x (r++s) a = ancestor x s (ancestor x r a) := by
  induction r generalizing a with
  | nil => rfl
  | cons j r ih => simpa [ancestor] using ih (x (j a))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem branch_concordance (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (s : List (A → I)) (a b c : A) (x : I → A)
    (h : ancestor x s a = ancestor x s b) :
    branchMatch σ last ρ s a b c x = true := by
  induction s generalizing a b with
  | nil => rw [show b = a from h.symm,matching_pair]
  | cons j s ih =>
    rw [branchMatch]
    split
    · rfl
    · exact ih _ _ h

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem sweep_conclusive (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (r s z l l' : List (A → I)) (a b : A) (c : (I → A) → A) :
    conclusive (treeMatch σ last ρ (r ++ s ++ z) (paths l l' a b c)) (l++r) (l'++r) s a b := by
  intro x hx
  apply branch_concordance
  simp only [paths,ancestor_append] at hx ⊢
  rw [hx]

/-- `thm:swept` Expected contiguous width with moving terminal ancestry. -/
theorem sweep_chromosome (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hn : ∀ i a, 0 ≤ w i a)
    (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (S : Finset I) (r s z l l' : List (A → I)) (a b : A) (c : (I → A) → A)
    (h : branchValid w σ last ρ S (r ++ s ++ z))
    (hl : spaces l ∪ spaces l' ⊆ S) (hh : l'.length = l.length)
    (μ : (I → A) → ℝ) (hμ : founding s μ) (hB : 0 < s.length)
    (u : (I → A) → ℝ)
    (hu : killed (jump w) (treeMatch σ last ρ (r++s++z) (paths l l' a b c))
      0 (score (treeMatch σ last ρ (r++s++z) (paths l l' a b c))) u) :
    Real.exp (-1) / (s.length + Real.sqrt ((l.length + r.length:ℝ) * s.length)) ≤
      2 * mean (sweepLaw w s μ) u := by
  obtain ⟨hr,_,hs⟩ := separated_parts w σ last ρ S r s z h
  have hsep : separate (l++r) (l'++r) s := by
    intro j hj i hi p q
    have hi' : i q ∈ S ∨ i q ∈ spaces r := by
      have hq := spaces_mem _ _ hi q
      simp only [spaces_append, Finset.mem_union] at hq
      rcases hq with (h₁|h₁)|(h₁|h₁)
      · exact Or.inl (hl (Finset.mem_union_left _ h₁))
      · exact Or.inr h₁
      · exact Or.inl (hl (Finset.mem_union_right _ h₁))
      · exact Or.inr h₁
    intro he
    have hm := he ▸ spaces_mem s j hj p
    exact hi'.elim (fun h' => Finset.disjoint_left.mp hs h' hm)
      (fun h' => Finset.disjoint_left.mp hr h' hm)
  have hw' := sweep_width w hn hw _ u hu _ _ _ _ _ hsep
    (sweep_conclusive σ last ρ r s z l l' a b c) hB (by simp [hh])
    (sweepLaw w s μ) (sweep_nonneg w hn s μ hμ) (sweep_mass w hw s μ hμ)
    (sweep_founder w s μ hμ)
  simpa using hw'

end SweepTracts
