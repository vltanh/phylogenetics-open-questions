module
public import DependentQuartets.PatternComponents
public import DependentQuartets.Counts
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

def markedPatterns (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (marks : Fin B.b → Bool) : Law (Outcome B) :=
  Law.pi (fun i => if marks i then wrongPatternLaw else neutralPatternLaw mode B.q B.pos capB)

theorem marked_support (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (marks : Fin B.b → Bool) (x : Outcome B) (mass : (markedPatterns mode B capB marks).mass x ≠ 0)
    (i : Fin B.b) : evidence (x i) = if marks i then .wrongA else .neutral := by
  have positive : (if marks i then wrongPatternLaw else neutralPatternLaw mode B.q B.pos capB).mass (x i) ≠ 0 := by
    intro zero
    exact mass (Finset.prod_eq_zero (Finset.mem_univ i) zero)
  by_cases h : marks i
  · simp only [h,ite_true] at positive ⊢
    exact wrongPattern_support _ positive
  · simp [h] at positive ⊢
    exact neutralPattern_support mode B.q B.pos capB _ positive

theorem marked_counts (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (marks : Fin B.b → Bool) (x : Outcome B) (mass : (markedPatterns mode B capB marks).mass x ≠ 0) :
    count B .truth x = 0 ∧ count B .wrongB x = 0 ∧
      count B .wrongA x = (Finset.univ.filter (fun i => marks i = true)).card := by
  have support := marked_support mode B capB marks x mass
  constructor
  · unfold count
    have empty : (Finset.univ.filter (fun i => evidence (x i) = .truth)) = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,support i]
      cases h : marks i <;> simp
    rw [empty,Finset.card_empty]
  constructor
  · unfold count
    have empty : (Finset.univ.filter (fun i => evidence (x i) = .wrongB)) = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,support i]
      cases h : marks i <;> simp
    rw [empty,Finset.card_empty]
  · unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,support i]
    cases h : marks i <;> simp

theorem marked_marginal (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (marks : Fin B.b → Bool) (i : Fin B.b) (p : Pattern) :
    (∑ x : Outcome B, if x i = p then (markedPatterns mode B capB marks).mass x else 0) =
      if marks i then wrongPatternLaw.mass p else (neutralPatternLaw mode B.q B.pos capB).mass p := by
  have h := Law.pi_marginal (fun i => if marks i then wrongPatternLaw else neutralPatternLaw mode B.q B.pos capB) i p
  by_cases mark : marks i <;> simpa [markedPatterns,mark] using h

/-- Finite expectations can discard zero-mass outcomes without conditioning on them. -/
theorem law_sum_constant {α : Type} [Fintype α] (P : Law α) (f : α → ℝ) (C : ℝ)
    (same : ∀ x, P.mass x ≠ 0 → f x = C) : (∑ x, P.mass x*f x) = C := by
  calc
    _ = ∑ x, P.mass x*C := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : P.mass x = 0
      · simp [h]
      · rw [same x h]
    _ = C := by rw [← Finset.sum_mul,P.normalized,one_mul]

end DependentQuartets
