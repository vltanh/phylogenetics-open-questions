import CladeClosure.Policies

namespace CladeClosure

variable {R I : Type*} [Fintype R] [Fintype I] [Nonempty I] [DecidableEq I]

theorem bipartite_to_matrix (A B : R → I → ℤ) (σ : R → I)
    (p : Sum I R → ℝ)
    (hp : EdgePotential (bipartiteEdge σ) (fun a b => (bipartiteWeight A B a b : ℝ)) p) :
    MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) 0
      (fun j => p (.inl j)) := by
  intro r
  have hleft : rowMax (fun r j => (A r j : ℝ)) (fun j => p (.inl j)) r ≤ p (.inr r) := by
    apply finiteMax_le
    intro j
    have he := hp (.inl j) (.inr r) trivial
    change (A r j : ℝ) ≤ p (.inr r) - p (.inl j) at he
    linarith
  have hright := hp (.inr r) (.inl (σ r)) rfl
  change ((-B r (σ r) : ℤ) : ℝ) ≤ p (.inl (σ r)) - p (.inr r) at hright
  push_cast at hright
  have hmax := le_finiteMax (fun j => p (.inl j) + (B r j : ℝ)) (σ r)
  change p (.inl (σ r)) + (B r (σ r) : ℝ) ≤
    rowMax (fun r j => (B r j : ℝ)) (fun j => p (.inl j)) r at hmax
  linarith

theorem weak_integer_iff_strict (A B : R → I → ℤ) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ((Fintype.card I : ℝ) + (Fintype.card R : ℝ)) * ε < 1) :
    (∃ x, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) 0 x) ↔
      ∃ x, StrictMatrix (fun r j => (A r j : ℝ) - ε) (fun r j => (B r j : ℝ)) x := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun r => ?_⟩
    have hs := rowMax_shift (fun r j => (A r j : ℝ)) x r (-ε)
    have hr := hx r
    simpa only [sub_eq_add_neg] using (show
      rowMax (fun r j => (A r j : ℝ) + -ε) x r <
        rowMax (fun r j => (B r j : ℝ)) x r by linarith)
  · rintro ⟨x, hx⟩
    have hw : ∀ r, ∃ j, rowMax (fun r j => (B r j : ℝ)) x r = x j + (B r j : ℝ) :=
      fun r => finiteMax_attained (fun j => x j + (B r j : ℝ))
    choose σ hσ using hw
    let p : Sum I R → ℝ := Sum.elim x (fun r => rowMax (fun r j => (A r j : ℝ)) x r)
    have hrelaxed : ∀ a b, bipartiteEdge σ a b →
        (bipartiteWeight A B a b : ℝ) ≤ p b - p a + ε := by
      intro a b hab
      cases a with
      | inl j =>
        cases b with
        | inl k => exact False.elim hab
        | inr r =>
          have hm := le_finiteMax (fun j => x j + (A r j : ℝ)) j
          change x j + (A r j : ℝ) ≤ rowMax (fun r j => (A r j : ℝ)) x r at hm
          change (A r j : ℝ) ≤ rowMax (fun r j => (A r j : ℝ)) x r - x j + ε
          linarith
      | inr r =>
        cases b with
        | inr s => exact False.elim hab
        | inl j =>
          change σ r = j at hab
          subst j
          have hr := hx r
          have hs := rowMax_shift (fun r j => (A r j : ℝ)) x r (-ε)
          simp only [← sub_eq_add_neg] at hs
          rw [hs, hσ r] at hr
          change ((-B r (σ r) : ℤ) : ℝ) ≤
            x (σ r) - rowMax (fun r j => (A r j : ℝ)) x r + ε
          push_cast
          linarith
    have hc : (Fintype.card (Sum I R) : ℝ) * ε < 1 := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hsmall
    obtain ⟨y, hy⟩ := integer_relaxation (bipartiteEdge σ) (bipartiteWeight A B)
      p ε hε.le hc hrelaxed
    exact ⟨fun j => y (.inl j), bipartite_to_matrix A B σ y hy⟩

theorem strictness_epsilon_valid (m q : ℕ) :
    0 < strictnessEpsilon m q ∧ strictnessEpsilon m q ≤ 1 ∧
      ((m : ℝ) + (q : ℝ)) * strictnessEpsilon m q < 1 := by
  have hd : 0 < (m : ℝ) + (q : ℝ) + 1 := by positivity
  unfold strictnessEpsilon
  constructor
  · exact one_div_pos.mpr hd
  constructor
  · apply (div_le_iff₀ hd).mpr
    have hm : 0 ≤ (m : ℝ) := by positivity
    have hq : 0 ≤ (q : ℝ) := by positivity
    nlinarith
  · rw [mul_one_div]
    apply (div_lt_iff₀ hd).mpr
    nlinarith

theorem integer_shift_no_ties (a b : ℤ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (a : ℝ) - ε ≠ (b : ℝ) := by
  intro h
  have hab : (0 : ℝ) < ((a - b : ℤ) : ℝ) := by push_cast; linarith
  have hab1 : ((a - b : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h₀ : 0 < a - b := by exact_mod_cast hab
  have h₁ : a - b < 1 := by exact_mod_cast hab1
  omega

theorem strict_integer_iff_margin (A B : R → I → ℤ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : ((Fintype.card I : ℝ) + (Fintype.card R : ℝ)) * δ ≤ 1) :
    (∃ x, StrictMatrix (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) x) ↔
      ∃ x, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) δ x := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hw : ∀ r, ∃ j, rowMax (fun r j => (B r j : ℝ)) x r = x j + (B r j : ℝ) :=
      fun r => finiteMax_attained (fun j => x j + (B r j : ℝ))
    choose σ hσ using hw
    let p : Sum I R → ℝ := Sum.elim x (fun r =>
      (rowMax (fun r j => (A r j : ℝ)) x r + rowMax (fun r j => (B r j : ℝ)) x r) / 2)
    have hp : ∀ a b, bipartiteEdge σ a b → (bipartiteWeight A B a b : ℝ) < p b - p a := by
      intro a b hab
      cases a with
      | inl j =>
        cases b with
        | inl k => exact False.elim hab
        | inr r =>
          have hm := le_finiteMax (fun j => x j + (A r j : ℝ)) j
          have hr := hx r
          change x j + (A r j : ℝ) ≤ rowMax (fun r j => (A r j : ℝ)) x r at hm
          change (A r j : ℝ) <
            (rowMax (fun r j => (A r j : ℝ)) x r + rowMax (fun r j => (B r j : ℝ)) x r) / 2 - x j
          linarith
      | inr r =>
        cases b with
        | inr s => exact False.elim hab
        | inl j =>
          change σ r = j at hab
          subst j
          have hr := hx r
          have he := hσ r
          change ((-B r (σ r) : ℤ) : ℝ) < x (σ r) -
            (rowMax (fun r j => (A r j : ℝ)) x r + rowMax (fun r j => (B r j : ℝ)) x r) / 2
          push_cast
          linarith
    have hc : (Fintype.card (Sum I R) : ℝ) * δ ≤ 1 := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hsmall
    obtain ⟨y, hy⟩ := integer_strict_uniform (bipartiteEdge σ) (bipartiteWeight A B) p δ hδ.le hc hp
    refine ⟨fun j => y (.inl j), fun r => ?_⟩
    have hrow := hy (.inr r) (.inl (σ r)) rfl
    change ((-B r (σ r) : ℤ) : ℝ) + δ ≤ y (.inl (σ r)) - y (.inr r) at hrow
    push_cast at hrow
    have hleft : rowMax (fun r j => (A r j : ℝ)) (fun j => y (.inl j)) r ≤
        y (.inl (σ r)) + (B r (σ r) : ℝ) - δ := by
      apply finiteMax_le
      intro j
      have hcol := hy (.inl j) (.inr r) trivial
      change (A r j : ℝ) + δ ≤ y (.inr r) - y (.inl j) at hcol
      linarith
    have hright := le_finiteMax (fun j => y (.inl j) + (B r j : ℝ)) (σ r)
    change y (.inl (σ r)) + (B r (σ r) : ℝ) ≤
      rowMax (fun r j => (B r j : ℝ)) (fun j => y (.inl j)) r at hright
    linarith
  · rintro ⟨x, hx⟩
    refine ⟨x, fun r => ?_⟩
    have hr := hx r
    linarith

end CladeClosure
