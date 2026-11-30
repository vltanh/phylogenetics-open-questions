import MinSGTGap.Main
/-! Exact decision and optimization consequences of the earlier MinSGTGap reduction.
The imported constructive bounds are prior repository work, not axioms. -/
namespace MinSGTDecision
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
  constructor
  · intro hk
    exact MinSGTGap.coloring_upper_witness H n v₀ address hhead h hdepth k hk
  · rintro ⟨u, hu, hupper⟩
    obtain ⟨j, hj, hlower⟩ :=
      MinSGTGap.candidate_extraction H n v₀ address hhead u hu
    have hgapZ : (baseBound (Fintype.card V) h : ℤ) <
        2 * ((n+1 : ℕ) : ℤ) := by exact_mod_cast hgap
    have hjk : j ≤ k := by
      by_contra hnle
      have hstep : (k : ℤ) + 1 ≤ (j : ℤ) := by omega
      have hcoef : (0 : ℤ) ≤ 2 * ((n+1 : ℕ) : ℤ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hstep hcoef
      nlinarith
    obtain ⟨color, hproper⟩ := hj
    refine ⟨fun v => Fin.castLE hjk (color v), ?_⟩
    intro v w hvw heq
    exact hproper v w hvw (Fin.castLE_injective hjk heq)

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
  refine ⟨MinSGTGap.chromatic_lower_bound H n v₀ address hhead χ hmin u hu, ?_⟩
  obtain ⟨w, hw, hupper⟩ :=
    MinSGTGap.coloring_upper_witness H n v₀ address hhead h hdepth χ hχ
  have hgapZ : (baseBound (Fintype.card V) h : ℤ) <
      2 * ((n+1 : ℕ) : ℤ) := by exact_mod_cast hgap
  have hc := hopt w hw
  nlinarith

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
  obtain ⟨j, hj, hjcost⟩ :=
    MinSGTGap.candidate_extraction H n v₀ address hhead u hu
  have hlow : χ ≤ j := hmin j hj
  have hhigh := (optimal_window H n v₀ address hhead h hdepth hgap
    χ hχ hmin u hu hopt).2
  have hle : j ≤ χ := by
    by_contra hnle
    have hstep : (χ : ℤ) + 1 ≤ (j : ℤ) := by omega
    have hcoef : (0 : ℤ) ≤ 2 * ((n+1 : ℕ) : ℤ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstep hcoef
    nlinarith
  exact ⟨j, hj, Nat.le_antisymm hle hlow, hjcost⟩

end MinSGTDecision
