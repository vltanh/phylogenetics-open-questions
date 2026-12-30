module

public import TandemEventFPT.History

public section

open scoped BigOperators

namespace TandemEventFPT

/-- The tagged-word distance is a metric bounded by two. -/
theorem coded_metric_axioms {m : ℕ} (decode : Word m Bool → Option (CNF m))
    (x y z : TaggedWord m) :
    (codedMetric decode x y = 0 ↔ x = y) ∧
    codedMetric decode x y = codedMetric decode y x ∧
    codedMetric decode x z ≤ codedMetric decode x y + codedMetric decode y z ∧
    codedMetric decode x y ≤ 2 := by
  classical
  have zero (a b : TaggedWord m) : codedMetric decode a b = 0 ↔ a = b := by
    unfold codedMetric
    split_ifs <;> simp_all
  have symm (a b : TaggedWord m) : codedMetric decode a b = codedMetric decode b a := by
    by_cases h : a = b
    · subst b; rfl
    · simp [codedMetric, h, Ne.symm h, or_comm]
  have upper (a b : TaggedWord m) : codedMetric decode a b ≤ 2 := by
    unfold codedMetric
    split_ifs <;> omega
  refine ⟨zero x y, symm x y, ?_, upper x y⟩
  by_cases hx : x = y
  · subst y
    simp [(zero x x).2 rfl]
  · by_cases hy : y = z
    · subst z
      simp [(zero y y).2 rfl]
    · have hxy : codedMetric decode x y ≠ 0 := fun h => hx ((zero x y).1 h)
      have hyz : codedMetric decode y z ≠ 0 := fun h => hy ((zero y z).1 h)
      have h := upper x z
      omega

private theorem terminalWord_inj {m : ℕ} (code : Word m Bool) :
    Function.Injective (terminalWord code) := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun w : TaggedWord m => w.1.val) hij

/-- The three tagged terminals have median cost at most three exactly for satisfiable formulas. -/
theorem three_leaf_formula {m : ℕ} (decode : Word m Bool → Option (CNF m))
    (code : Word m Bool) (formula : CNF m) (reads : decode code = some formula) :
    (∃ center, threeTerms decode code center ≤ 3) ↔
      ∃ assignment, satisfies formula assignment = true := by
  classical
  constructor
  · rintro ⟨center, hcost⟩
    by_contra hno
    have hdist (tag : Fin 3) : codedMetric decode center (terminalWord code tag) =
        if center = terminalWord code tag then 0 else 2 := by
      have hfalse₁ : ¬ isSuccess decode center (terminalWord code tag) := by
        intro h
        have htag := h.2.2.1
        change tag.val = 3 at htag
        omega
      have hfalse₂ : ¬ isSuccess decode (terminalWord code tag) center := by
        rintro ⟨_, _, _, heq, form, hf, hs⟩
        change code = center.2.1 at heq
        rw [← heq, reads, Option.some.injEq] at hf
        subst form
        exact hno ⟨center.2.2, hs⟩
      simp [codedMetric, hfalse₁, hfalse₂]
    have h01 : terminalWord code 0 ≠ terminalWord code 1 := (terminalWord_inj code).ne (by decide)
    have h02 : terminalWord code 0 ≠ terminalWord code 2 := (terminalWord_inj code).ne (by decide)
    have h12 : terminalWord code 1 ≠ terminalWord code 2 := (terminalWord_inj code).ne (by decide)
    simp only [threeTerms, Fin.sum_univ_three, hdist] at hcost
    by_cases h₀ : center = terminalWord code 0 <;> by_cases h₁ : center = terminalWord code 1 <;>
      by_cases h₂ : center = terminalWord code 2 <;> simp_all
  · rintro ⟨assignment, hsat⟩
    let witness : TaggedWord m := (3, code, assignment)
    have hunit (tag : Fin 3) : codedMetric decode witness (terminalWord code tag) = 1 := by
      have hneq : witness ≠ terminalWord code tag := by
        intro h
        have ht := congrArg (fun w : TaggedWord m => w.1.val) h
        change 3 = tag.val at ht
        omega
      have hsuccess : isSuccess decode (terminalWord code tag) witness := by
        exact ⟨tag.isLt, fun _ => rfl, rfl, rfl, formula, reads, hsat⟩
      simp [codedMetric, hneq, hsuccess]
    exact ⟨witness, by simp [threeTerms, hunit]⟩

/-- The bounded tandem instance for the tagged metric is feasible exactly when the formula is satisfiable. -/
theorem three_leaf_metric_feasible {m : ℕ} (decode : Word m Bool → Option (CNF m))
    (code : Word m Bool) (formula : CNF m) (reads : decode code = some formula) :
    feasible 2 1 (fun i (_ : Fin 1) => terminalWord code i)
      (fun x y => codedMetric decode (x 0) (y 0)) (fun _ => 0) 3 ↔
      ∃ assignment, satisfies formula assignment = true := by
  apply Iff.trans (three_leaf_median (codedMetric decode) _ _ _ (terminalWord code) 3)
  · exact three_leaf_formula decode code formula reads
  · intro x
    exact (coded_metric_axioms decode x x x).1.mpr rfl
  · intro x y
    exact (coded_metric_axioms decode x y x).2.1
  · intro x y z
    exact (coded_metric_axioms decode x y z).2.2.1

end TandemEventFPT
