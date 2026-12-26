import TKFConvergence.Budget

namespace TKFConvergence

open scoped BigOperators

variable {F Θ : Type*}

theorem canonical_maximum_exists [Fintype F] [Nonempty F]
    (score : F → Θ → ℝ) (rank : F → ℕ) (t : Θ) :
    ∃ f, CanonicalMaximum score rank t f := by
  classical
  obtain ⟨f, _, hf⟩ := Finset.univ.exists_max_image
    (fun g : F => score g t) Finset.univ_nonempty
  let S : Finset F := Finset.univ.filter (fun g => score g t = score f t)
  have hn : S.Nonempty := ⟨f, by simp [S]⟩
  obtain ⟨g, hg, hgr⟩ := S.exists_min_image rank hn
  have hgf : score g t = score f t := (Finset.mem_filter.mp hg).2
  refine ⟨g, ?_, ?_⟩
  · intro k
    rw [hgf]
    exact hf k (Finset.mem_univ k)
  · intro k hk
    apply hgr k
    simp [S, hk, hgf]

theorem better_irrefl (profile : F → ℝ) (rank : F → ℕ) (f : F) :
    ¬Better profile rank f f := by
  simp [Better]

theorem better_trans (profile : F → ℝ) (rank : F → ℕ) {f g h : F}
    (hfg : Better profile rank f g) (hgh : Better profile rank g h) :
    Better profile rank f h := by
  rcases hfg with hfg | ⟨efg, rfg⟩
  · rcases hgh with hgh | ⟨egh, _⟩
    · exact Or.inl (lt_trans hfg hgh)
    · exact Or.inl (egh ▸ hfg)
  · rcases hgh with hgh | ⟨egh, rgh⟩
    · exact Or.inl (efg.symm ▸ hgh)
    · exact Or.inr ⟨efg.trans egh, lt_trans rgh rfg⟩

/-- A nonstationary exact step increases profile value or decreases fixed tie rank. -/
theorem canonical_step (score : F → Θ → ℝ) (fit : F → Θ)
    (hfit : ExactFit score fit) (rank : F → ℕ) (hrank : Function.Injective rank)
    {f g : F} {t : Θ} (hcurrent : ∀ u, score f u ≤ score f t)
    (hnext : CanonicalMaximum score rank t g) (hne : f ≠ g) :
    Better (fun k => score k (fit k)) rank f g := by
  have ef : score f t = score f (fit f) :=
    le_antisymm (hfit f t) (hcurrent (fit f))
  have hfg : score f t ≤ score g t := hnext.1 f
  have hgg : score g t ≤ score g (fit g) := hfit g t
  have hp : score f (fit f) ≤ score g (fit g) := by linarith
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact Or.inl hlt
  · have et : score f t = score g t := by linarith
    have hr : rank g ≤ rank f := hnext.2 f et
    have hrne : rank g ≠ rank f := by
      intro he
      exact hne (hrank he).symm
    exact Or.inr ⟨heq, lt_of_le_of_ne hr hrne⟩

theorem better_reachable (profile : F → ℝ) (rank : F → ℕ) (x : ℕ → F)
    (N : ℕ) (hstep : ∀ k < N, Better profile rank (x k) (x (k + 1))) :
    ∀ j, j ≤ N → ∀ i < j, Better profile rank (x i) (x j) := by
  intro j
  induction j with
  | zero => intro hj i hi; omega
  | succ j ih =>
      intro hj i hi
      by_cases hij : i = j
      · subst i
        exact hstep j (by omega)
      · have hi' : i < j := by omega
        exact better_trans profile rank (ih (by omega) i hi') (hstep j (by omega))

theorem no_long_better_chain [Fintype F]
    (profile : F → ℝ) (rank : F → ℕ) (x : ℕ → F) :
    ¬(∀ k < Fintype.card F, Better profile rank (x k) (x (k + 1))) := by
  classical
  intro hstep
  let g : Fin (Fintype.card F + 1) → F := fun i => x i.val
  have hi : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hb := better_reachable profile rank x (Fintype.card F) hstep
        j.val (by omega) i.val hlt
      have he : x i.val = x j.val := hij
      rw [he] at hb
      exact False.elim (better_irrefl profile rank (x j.val) hb)
    · exact heq
    · have hb := better_reachable profile rank x (Fintype.card F) hstep
        i.val (by omega) j.val hgt
      have he : x i.val = x j.val := hij
      rw [he] at hb
      exact False.elim (better_irrefl profile rank (x j.val) hb)
  have hc := Fintype.card_le_of_injective g hi
  simp only [Fintype.card_fin] at hc
  omega

/-- At most card(F)-1 changes, followed by a stationary comparison. -/
theorem canonical_termination [Fintype F]
    (score : F → Θ → ℝ) (fit : F → Θ) (hfit : ExactFit score fit)
    (rank : F → ℕ) (hrank : Function.Injective rank)
    (x : ℕ → F) (t : ℕ → Θ)
    (hm : ∀ k u, score (x k) u ≤ score (x k) (t k))
    (hv : ∀ k, CanonicalMaximum score rank (t k) (x (k + 1))) :
    ∃ k < Fintype.card F, x (k + 1) = x k := by
  classical
  by_contra h
  have hs : ∀ k < Fintype.card F,
      Better (fun f => score f (fit f)) rank (x k) (x (k + 1)) := by
    intro k hk
    apply canonical_step score fit hfit rank hrank (hm k) (hv k)
    intro heq
    exact h ⟨k, hk, heq.symm⟩
  exact no_long_better_chain (fun f => score f (fit f)) rank x hs

theorem terminal_coordinate_optimum (score : F → Θ → ℝ) (rank : F → ℕ)
    {f g : F} {t : Θ} (hm : ∀ u, score f u ≤ score f t)
    (hv : CanonicalMaximum score rank t g) (heq : g = f) :
    (∀ u, score f u ≤ score f t) ∧ (∀ h, score h t ≤ score f t) := by
  subst g
  exact ⟨hm, hv.1⟩

/-- A certified global fitting error, not local ascent, suffices for strict progress. -/
theorem certified_improvement (score : F → Θ → ℝ) (fit : F → Θ)
    (hfit : ExactFit score fit) {f g : F} {t : Θ} {eps : ℝ}
    (herror : score f (fit f) ≤ score f t + eps)
    (hgain : score f t + eps < score g t) :
    score f (fit f) < score g (fit g) := by
  exact lt_of_lt_of_le (lt_of_le_of_lt herror hgain) (hfit g t)

theorem certified_stop (score : F → Θ → ℝ) (rank : F → ℕ)
    {f g : F} {t : Θ} {eps : ℝ}
    (hfiterror : ∀ u, score f u ≤ score f t + eps)
    (hnext : CanonicalMaximum score rank t g)
    (hstop : score g t ≤ score f t + eps) :
    (∀ u, score f u ≤ score f t + eps) ∧
    (∀ h, score h t ≤ score f t + eps) := by
  exact ⟨hfiterror, fun h => (hnext.1 h).trans hstop⟩

theorem certified_change_bound [Fintype F] (score : F → Θ → ℝ)
    (fit : F → Θ) (hfit : ExactFit score fit)
    (x : ℕ → F) (t : ℕ → Θ) (eps : ℕ → ℝ)
    (herror : ∀ k, score (x k) (fit (x k)) ≤ score (x k) (t k) + eps k) :
    ¬(∀ k < Fintype.card F,
      score (x k) (t k) + eps k < score (x (k + 1)) (t k)) := by
  intro hgain
  apply no_long_better_chain (fun f => score f (fit f)) (fun _ => 0) x
  intro k hk
  exact Or.inl (certified_improvement score fit hfit (herror k) (hgain k hk))

theorem global_from_profiles (score : F → Θ → ℝ) (fit : F → Θ)
    (hfit : ExactFit score fit) (best : F)
    (hbest : ∀ f, score f (fit f) ≤ score best (fit best)) :
    ∀ f t, score f t ≤ score best (fit best) := by
  intro f t
  exact (hfit f t).trans (hbest f)

theorem global_profile_exists [Fintype F] [Nonempty F]
    (score : F → Θ → ℝ) (fit : F → Θ) (hfit : ExactFit score fit) :
    ∃ best, ∀ f t, score f t ≤ score best (fit best) := by
  classical
  obtain ⟨best, _, hb⟩ := Finset.univ.exists_max_image
    (fun f : F => score f (fit f)) Finset.univ_nonempty
  exact ⟨best, global_from_profiles score fit hfit best
    (fun f => hb f (Finset.mem_univ f))⟩

end TKFConvergence
