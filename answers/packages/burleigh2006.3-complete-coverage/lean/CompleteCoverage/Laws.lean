import CompleteCoverage.Parity

namespace CompleteCoverage

universe u v
open scoped BigOperators
variable {α : Type u} [DecidableEq α] [Fintype α]

/-- Every finite distribution on actual full-taxon valid rooted trees. Repeated
atoms and zero weights are permitted; thus this includes every ordinary law. -/
structure Law (α : Type u) [DecidableEq α] [Fintype α] where
  size : ℕ
  tree : Fin size → Tree α
  weight : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  valid : ∀ i, Valid (tree i)
  full : ∀ i, leaves (tree i) = Finset.univ

def Law.expect (P : Law α) (f : Tree α → ℝ) : ℝ :=
  ∑ i, P.weight i * f (P.tree i)

def Law.observe (P : Law α) (w : (α → Bool) → ℝ)
    (f : (α → Bool) → Tree α → ℝ) : ℝ :=
  ∑ keep, w keep * P.expect (fun t => f keep (restrict keep t))

def Identifiable (C : Finset α) (w : (α → Bool) → ℝ) : Prop :=
  ∀ P Q : Law α, (∀ f, P.observe w f = Q.observe w f) →
    P.expect (fun t => indicator (Clade C t)) =
      Q.expect (fun t => indicator (Clade C t))

noncomputable def Law.ofFunction {ι : Type v} [Fintype ι]
    (t : ι → Tree α) (p : ι → ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hv : ∀ i, Valid (t i)) (hf : ∀ i, leaves (t i) = Finset.univ) : Law α where
  size := Fintype.card ι
  tree := fun j => t ((Fintype.equivFin ι).symm j)
  weight := fun j => p ((Fintype.equivFin ι).symm j)
  nonneg := fun j => hn _
  total := ((Fintype.equivFin ι).symm.sum_comp p).trans ht
  valid := fun j => hv _
  full := fun j => hf _

theorem Law.ofFunction_expect {ι : Type v} [Fintype ι]
    (t : ι → Tree α) (p : ι → ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hv : ∀ i, Valid (t i)) (hf : ∀ i, leaves (t i) = Finset.univ)
    (f : Tree α → ℝ) :
    (Law.ofFunction t p hn ht hv hf).expect f = ∑ i, p i * f (t i) := by
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => p i * f (t i))

theorem Law.expect_congr (P : Law α) (f g : Tree α → ℝ)
    (h : ∀ t, Valid t → leaves t = Finset.univ → f t = g t) :
    P.expect f = P.expect g := by
  apply Finset.sum_congr rfl
  intro i _
  rw [h _ (P.valid i) (P.full i)]

theorem Law.expect_zero (P : Law α) : P.expect (fun _ => 0) = 0 := by
  simp [Law.expect]

/-- Selecting records with the full mask isolates the full-data expectation. -/
theorem Law.observe_full (P : Law α) (w : (α → Bool) → ℝ) (g : Tree α → ℝ) :
    P.observe w (fun keep t => if keep = (fun _ => true) then g t else 0) =
      w (fun _ => true) * P.expect g := by
  classical
  unfold Law.observe
  have he : ∀ keep : α → Bool,
      P.expect (fun t => if keep = (fun _ => true) then g (restrict keep t) else 0) =
        if keep = (fun _ => true) then P.expect g else 0 := by
    intro keep
    by_cases hk : keep = (fun _ => true)
    · subst keep
      simp only [if_pos rfl]
      apply P.expect_congr
      intro t hv _
      simp [restrict_all t hv]
    · simp [hk, Law.expect_zero]
  simp_rw [he, mul_ite, mul_zero]
  simp

theorem positive_full_mask_identifies (C : Finset α) (w : (α → Bool) → ℝ)
    (hw : w (fun _ => true) ≠ 0) : Identifiable C w := by
  intro P Q h
  have hh := h (fun keep t => if keep = (fun _ => true) then
    indicator (Clade C t) else 0)
  rw [P.observe_full, Q.observe_full] at hh
  exact mul_left_cancel₀ hw hh

noncomputable def parityLaw (c d : List α) (hn : (c ++ d).Nodup)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (x : α) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : Law α :=
  Law.ofFunction (bicomb c d) (maskMass s)
    (mask_mass_nonneg s hs) (mask_mass_sum s x)
    (valid_bicomb c d hn) (by
      intro b
      rw [leaves_bicomb]
      ext y
      simp [hcover y])

theorem parityLaw_expect (c d : List α) (hn : (c ++ d).Nodup)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (x : α) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (f : Tree α → ℝ) :
    (parityLaw c d hn hcover x s hs).expect f =
      maskExpectation s (fun b => f (bicomb c d b)) := by
  apply Law.ofFunction_expect

theorem parityLaw_observe (c d : List α) (hn : (c ++ d).Nodup)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (x : α) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (w : (α → Bool) → ℝ)
    (f : (α → Bool) → Tree α → ℝ) :
    (parityLaw c d hn hcover x s hs).observe w f =
      observedExpectation c d w s f := by
  unfold Law.observe observedExpectation
  apply Finset.sum_congr rfl
  intro keep _
  rw [parityLaw_expect]

/-- The complete occupancy boundary, for every prescribed nontrivial clade. -/
theorem complete_coverage_iff (c d : List α)
    (hn : (c ++ d).Nodup) (hc : 2 ≤ c.toFinset.card) (hd : d ≠ [])
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (w : (α → Bool) → ℝ) :
    Identifiable c.toFinset w ↔ w (fun _ => true) ≠ 0 := by
  constructor
  · intro hi hz
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
    have hcd : List.Disjoint c d := hn.disjoint
    let s := sign (targetMask c.toFinset)
    have hs : s = 1 ∨ s = -1 := sign_cases _
    have hns : -s = 1 ∨ -s = -1 := by
      rcases hs with hs | hs <;> simp [hs]
    let P := parityLaw c d hn hcover x s hs
    let Q := parityLaw c d hn hcover x (-s) hns
    have hw : ∀ keep, w keep ≠ 0 → ∃ y, keep y = false := by
      intro keep hk
      by_contra he
      have ha : keep = (fun _ => true) := by
        funext y
        have hy : keep y ≠ false := by intro h; exact he ⟨y,h⟩
        cases hy' : keep y <;> simp_all
      exact hk (ha ▸ hz)
    have ho : ∀ f, P.observe w f = Q.observe w f := by
      intro f
      rw [parityLaw_observe, parityLaw_observe]
      exact proper_joint_experiments_equal c d w hw s f
    have hp := hi P Q ho
    change P.expect _ = Q.expect _ at hp
    rw [parityLaw_expect, parityLaw_expect] at hp
    have hg := clade_gap_pos c d hc hd hcd hcover
    exact (ne_of_lt hg) hp.symm
  · exact positive_full_mask_identifies c.toFinset w

end CompleteCoverage
