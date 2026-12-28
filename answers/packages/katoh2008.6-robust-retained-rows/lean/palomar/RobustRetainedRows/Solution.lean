import RobustRetainedRows.Defs

namespace RobustRetainedRowsChallenge

open RobustRetainedRows

theorem cut_exact {α : Type} [Fintype α] [DecidableEq α]
    (n m t i j : ℕ) (profile : ℕ → α → ℚ) (opening extension reject : ℚ)
    (x : ℕ → α) (p : Path) (hp : complete n m p) (hmatch : matched p i j)
    (hopen : 0 ≤ opening) (hext : 0 ≤ extension) :
    cutGains n m t i j profile opening extension reject x p =
      omittedGains n m t i j profile opening extension reject x p := by
  sorry

theorem negative_regret_sound {α : Type} [Fintype α] [DecidableEq α]
    (n m t i j : ℕ) (profile : ℕ → α → ℚ) (opening extension reject r : ℚ)
    (x : ℕ → α) (p : Path) (hp : complete n m p) (hmatch : matched p i j)
    (hmax : IsGreatest (omittedGains n m t i j profile opening extension reject x p) r)
    (hneg : r < 0) :
    ∀ y d, changes 0 n x y ≤ t → validDecision n m d →
      (∀ e, validDecision n m e →
        decisionScore profile opening extension reject y e ≤ decisionScore profile opening extension reject y d) →
      decisionMatches i j d := by
  classical
  intro y d hy hd hopt
  by_contra hn
  have hm :
      decisionScore profile opening extension reject y d - pathScore profile opening extension y p ∈
        omittedGains n m t i j profile opening extension reject x p :=
    ⟨y, d, hy, hd, hn, rfl⟩
  have hle := hmax.2 hm
  have hp' : validDecision n m (some p) := hp
  have hscore := hopt (some p) hp'
  change pathScore profile opening extension y p ≤ decisionScore profile opening extension reject y d at hscore
  linarith

theorem zero_budget_equivalence {α : Type} [Fintype α] [DecidableEq α]
    (n m i j : ℕ) (profile : ℕ → α → ℚ) (opening extension reject r : ℚ)
    (x : ℕ → α) (p : Path) (hp : complete n m p) (hmatch : matched p i j)
    (hnominal : ∀ q, complete n m q → pathScore profile opening extension x q ≤ pathScore profile opening extension x p)
    (hmax : IsGreatest (omittedGains n m 0 i j profile opening extension reject x p) r) :
    r < 0 ↔ ∀ d, validDecision n m d →
      (∀ e, validDecision n m e →
        decisionScore profile opening extension reject x e ≤ decisionScore profile opening extension reject x d) →
      decisionMatches i j d := by
  sorry

theorem overlay_projection (m : ℕ) (rows : PrivateRows) (keep : ℕ → Bool) :
    (overlay m rows).filter (retained keep) =
      overlay m (rows.filter (fun row => keep row.1)) := by
  sorry

end RobustRetainedRowsChallenge
