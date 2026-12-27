import PairDisentangling.Defs

namespace PairDisentangling

theorem detect_cost_le {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) : detectCost L p₀ p₁ ≤ k := by
  induction L with
  | done k o => simp [detectCost]
  | @ask k q next ih =>
      by_cases h : p₀ q = p₁ q
      · simp only [detectCost, if_pos h]
        have := ih (p₀ q)
        omega
      · simp [detectCost, h]

theorem detect_inl {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) (o : O)
    (h : detect L p₀ p₁ = .inl o) : run L p₀ = o ∧ run L p₁ = o := by
  induction L with
  | done k y => simpa [detect, run] using h
  | @ask k q next ih =>
      by_cases he : p₀ q = p₁ q
      · simp only [detect, if_pos he] at h
        have hh := ih (p₀ q) h
        simpa only [run, ← he] using hh
      · simp [detect, he] at h

theorem detect_inr {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) (q : Q)
    (h : detect L p₀ p₁ = .inr q) : p₀ q ≠ p₁ q := by
  induction L with
  | done k y => simp [detect] at h
  | @ask k r next ih =>
      by_cases he : p₀ r = p₁ r
      · simp only [detect, if_pos he] at h
        exact ih (p₀ r) h
      · have hr : r = q := by simpa [detect, he] using h
        simpa [hr] using he

/-- The detector is an algorithm on the unordered observations: its result
does not depend on the hidden ordering used to specify them. -/
theorem detect_observable {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ r₀ r₁ : Q → A)
    (hobs : ∀ q, ({p₀ q, p₁ q} : Finset A) = {r₀ q, r₁ q}) :
    detect L p₀ p₁ = detect L r₀ r₁ := by
  induction L with
  | done k o => rfl
  | @ask k q next ih =>
      by_cases hp : p₀ q = p₁ q
      · have hr₀ : r₀ q = p₀ q := by
          have hm : r₀ q ∈ ({p₀ q, p₁ q} : Finset A) := by
            rw [hobs q]
            simp
          simpa [← hp] using hm
        have hr₁ : r₁ q = p₀ q := by
          have hm : r₁ q ∈ ({p₀ q, p₁ q} : Finset A) := by
            rw [hobs q]
            simp
          simpa [← hp] using hm
        have hr : r₀ q = r₁ q := hr₀.trans hr₁.symm
        simp only [detect, if_pos hp, if_pos hr]
        rw [hr₀]
        exact ih (p₀ q)
      · have hr : r₀ q ≠ r₁ q := by
          intro he
          have hm₀ : p₀ q ∈ ({r₀ q, r₁ q} : Finset A) := by
            rw [← hobs q]
            simp
          have hm₁ : p₁ q ∈ ({r₀ q, r₁ q} : Finset A) := by
            rw [← hobs q]
            simp
          have h₀ : p₀ q = r₀ q := by simpa [← he] using hm₀
          have h₁ : p₁ q = r₀ q := by simpa [← he] using hm₁
          exact hp (h₀.trans h₁.symm)
        simp [detect, hp, hr]

/-- A correct single-object learner either finds a discordant query, or
certifies that both hidden objects have the same decoded output. -/
theorem adaptive_dichotomy {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) (o₀ o₁ : O)
    (h₀ : run L p₀ = o₀) (h₁ : run L p₁ = o₁) :
    detectCost L p₀ p₁ ≤ k ∧
      ((∃ o, detect L p₀ p₁ = .inl o ∧ o₀ = o ∧ o₁ = o) ∨
       (∃ q, detect L p₀ p₁ = .inr q ∧ p₀ q ≠ p₁ q)) := by
  refine ⟨detect_cost_le L p₀ p₁, ?_⟩
  cases hd : detect L p₀ p₁ with
  | inl o =>
      obtain ⟨ha, hb⟩ := detect_inl L p₀ p₁ o hd
      exact Or.inl ⟨o, rfl, h₀.symm.trans ha, h₁.symm.trans hb⟩
  | inr q => exact Or.inr ⟨q, rfl, detect_inr L p₀ p₁ q hd⟩

/-- Twelve oracle calls suffice per oriented query (one target query, eight
candidate bridge queries, and at most three joint-restriction queries). -/
theorem adaptive_pair_budget {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) :
    detectCost L p₀ p₁ + 12 * k + 12 * k ≤ pairBudget k := by
  have := detect_cost_le L p₀ p₁
  simp only [pairBudget]
  omega

theorem quadratic_budget (n : ℕ) :
    pairBudget ((n-2) * (n-3) / 2) ≤ 25 * n * n := by
  unfold pairBudget
  have hdiv : (n-2) * (n-3) / 2 ≤ (n-2) * (n-3) := Nat.div_le_self _ _
  have hprod : (n-2) * (n-3) ≤ n*n :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  nlinarith

end PairDisentangling
