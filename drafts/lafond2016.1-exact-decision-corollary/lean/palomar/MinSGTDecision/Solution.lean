import MinSGTDecision.Main
namespace MinSGTDecisionChallenge
open MinSGTGap
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem exact_budget_iff (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (h : ℕ) (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (hgap : baseBound (Fintype.card V) h < 2 * (n+1))
    (k : ℕ) :
    Colorable H k ↔
      ∃ u : MinSGTGap.Tree (Sum (V × Bool) Path), FullFeasible H n v₀ u ∧
        dlCost (fullAddress (n+1) address) u ≤
          2 * ((n+1 : ℕ) : ℤ) * k + (baseBound (Fintype.card V) h : ℤ) + 3 := by
  exact MinSGTDecision.exact_budget_iff H n v₀ address hhead h hdepth hgap k

theorem optimal_window (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (h : ℕ) (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (hgap : baseBound (Fintype.card V) h < 2 * (n+1))
    (χ : ℕ) (hχ : Colorable H χ)
    (hmin : ∀ j : ℕ, Colorable H j → χ ≤ j)
    (u : MinSGTGap.Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u)
    (hopt : ∀ w : MinSGTGap.Tree (Sum (V × Bool) Path), FullFeasible H n v₀ w →
      dlCost (fullAddress (n+1) address) u ≤ dlCost (fullAddress (n+1) address) w) :
    2 * ((n+1 : ℕ) : ℤ) * χ + 3 ≤ dlCost (fullAddress (n+1) address) u ∧
    dlCost (fullAddress (n+1) address) u <
      2 * ((n+1 : ℕ) : ℤ) * ((χ : ℤ) + 1) + 3 := by
  exact MinSGTDecision.optimal_window H n v₀ address hhead h hdepth hgap
    χ hχ hmin u hu hopt

theorem exact_extraction (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (h : ℕ) (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (hgap : baseBound (Fintype.card V) h < 2 * (n+1))
    (χ : ℕ) (hχ : Colorable H χ)
    (hmin : ∀ j : ℕ, Colorable H j → χ ≤ j)
    (u : MinSGTGap.Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u)
    (hopt : ∀ w : MinSGTGap.Tree (Sum (V × Bool) Path), FullFeasible H n v₀ w →
      dlCost (fullAddress (n+1) address) u ≤ dlCost (fullAddress (n+1) address) w) :
    ∃ j : ℕ, Colorable H j ∧ j = χ ∧
      2 * ((n+1 : ℕ) : ℤ) * j + 3 ≤ dlCost (fullAddress (n+1) address) u := by
  exact MinSGTDecision.exact_extraction H n v₀ address hhead h hdepth hgap
    χ hχ hmin u hu hopt

end MinSGTDecisionChallenge
