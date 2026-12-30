module

public import OptimalQuartetRates.Vote
public import OptimalQuartetRates.Swap
public import OptimalQuartetRates.Clock

@[expose] public noncomputable section
namespace OptimalQuartetRates
open Finset Filter

theorem parsimony_advantage {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (hk : 0 < k)
    (a b c : α) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : α → ℝ) (hp : ∀ x, 0 < p x) (gap : p b < p a) :
    let N := fun (v : Fin k → α) x => (univ.filter fun i => v i = x).card
    0 < ∑ v : Fin k → α, (∏ i, p (v i)) *
      (win (N v a) (N v b) (N v c) - win (N v b) (N v a) (N v c)) := by
  intro N
  apply vote_contrast k a b p hp gap
    (fun v => win (N v a) (N v b) (N v c) - win (N v b) (N v a) (N v c))
  · intro v
    have ea : N (Equiv.swap a b ∘ v) a = N v b := by
      simp [N, ← Equiv.eq_symm_apply]
    have eb : N (Equiv.swap a b ∘ v) b = N v a := by
      simp [N, ← Equiv.eq_symm_apply]
    have ec : N (Equiv.swap a b ∘ v) c = N v c := by
      simp [N, ← Equiv.eq_symm_apply,
        Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm]
    rw [ea, eb, ec, neg_sub]
  · intro v hv
    change N v b < N v a
    rcases lt_trichotomy (N v a) (N v b) with lt | eq | gt
    · have e : win (N v a) (N v b) (N v c) = 0 := ite_eq_left (Or.inl lt)
      linarith [(win_bounds (N v b) (N v a) (N v c)).1]
    · rw [eq, sub_self] at hv
      exact hv.false.elim
    · exact gt
  · refine ⟨fun _ => a, ?_⟩
    simp [N, ab, ac, win, hk, hk.ne]

theorem rate_replacement {ι : Type*} (xs : Finset ι) (w : ι → ℝ) (a b c : ι → ℕ)
    (nonneg : ∀ i ∈ xs, 0 ≤ w i)
    (pivotal : ∃ i ∈ xs, 0 < w i ∧ c i = 0 ∧ (b i = a i ∨ b i = a i + 1))
    (g : ℝ → ℝ) (r : ℝ) (better : 1/3 < g r)
    (slow : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (1/3)))
    (fast : Tendsto g atTop (nhds (1/3))) :
    let P := fun y => ∑ i ∈ xs, w i * voteChance (g y) (a i) (b i) (c i)
    (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), P x < P r) ∧
    (∀ᶠ x in atTop, P x < P r) := by
  have h := geneEndpointComparison g r better slow fast
  exact ⟨h.1.mono fun _ lt => vote_improves xs w a b c nonneg pivotal _ _ lt,
    h.2.mono fun _ lt => vote_improves xs w a b c nonneg pivotal _ _ lt⟩

end OptimalQuartetRates
