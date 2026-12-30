module

public import OrientedBlocks.Recurrence

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {b : Parameters} {em : Emissions σ} {q : ℝ}
  {seed A B C : WordPair σ → ℝ}

theorem silent_denominator (hq : 0 < q ∧ q < 1) (hb : valid b) :
    0 < 1 - q*bothSilent b :=
  sub_pos.mpr ((mul_le_of_le_one_right hq.1.le (silent_range hb).2.le).trans_lt hq.2)

/-- `thm:dp` A renewal solution admits a phased evaluation with arbitrary initial weights. -/
theorem phased_from_solution (hq : 0 < q ∧ q < 1) (hb : valid b)
    (h : solves q (cycleWeight b em) seed A) :
    ∃ B C, phasedWith q b em seed A B C := by
  let B := fun p => q * convolve A (ancestorWeight b em) p
  let C := convolve B (firstInsertWeight b em)
  refine ⟨B,C,fun p => ?_⟩
  have hb' : B p = q*(1-b.p 0)*(1-b.p 1)*A p +
      q*convolvePositive A (ancestorWeight b em) p := by
    unfold B
    rw [convolve_positive]
    simp [ancestorWeight]
    ring
  have hc : C p = (1-b.u 0)*B p + convolvePositive B (firstInsertWeight b em) p :=
    convolve_positive B (firstInsertWeight b em) p
  refine ⟨?_,hb',hc⟩
  have hp : A p = seed p + convolve C (secondInsertWeight b em) p := by
    rw [h p]
    unfold C B cycleWeight
    rw [convolve_assoc,convolve_assoc,convolve_scale,convolve_assoc]
  have he := convolve_positive C (secondInsertWeight b em) p
  change convolve C (secondInsertWeight b em) p =
    (1-b.u 1)*C p + convolvePositive C (secondInsertWeight b em) p at he
  rw [he,hc,hb'] at hp
  apply (eq_div_iff (silent_denominator hq hb).ne').mpr
  unfold bothSilent
  linarith

/-- `thm:dp` Each phased evaluation is unique by induction on the total prefix length. -/
theorem phased_unique {A' B' C' : WordPair σ → ℝ}
    (h : phasedWith q b em seed A B C) (h' : phasedWith q b em seed A' B' C') :
    A = A' ∧ B = B' ∧ C = C' := by
  have he : ∀ n : ℕ, ∀ p : WordPair σ, p.1.length+p.2.length = n →
      A p = A' p ∧ B p = B' p ∧ C p = C' p := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hp
      have ha := positive_congr (A := A) (A' := A') (ancestorWeight b em) p
        fun t ht => (ih _ (ht.trans_eq hp) t rfl).1
      have hb := positive_congr (A := B) (A' := B') (firstInsertWeight b em) p
        fun t ht => (ih _ (ht.trans_eq hp) t rfl).2.1
      have hc := positive_congr (A := C) (A' := C') (secondInsertWeight b em) p
        fun t ht => (ih _ (ht.trans_eq hp) t rfl).2.2
      obtain ⟨a,d,e⟩ := h p
      obtain ⟨a',d',e'⟩ := h' p
      rw [ha,hb,hc,←a'] at a
      rw [ha,a,←d'] at d
      rw [hb,d,←e'] at e
      exact ⟨a,d,e⟩
  exact ⟨funext fun p => (he _ p rfl).1,funext fun p => (he _ p rfl).2.1,
    funext fun p => (he _ p rfl).2.2⟩

theorem geometric_mass (hq : 0 < q ∧ q < 1) : probabilityMass (geometricCount q) := by
  have hs := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_left (1-q)
  rw [mul_inv_cancel₀ (sub_pos.mpr hq.2).ne'] at hs
  exact ⟨fun n => mul_nonneg (sub_pos.mpr hq.2).le (pow_nonneg hq.1.le n),
    hs.summable,hs.tsum_eq⟩

theorem geometric_likelihood (q : ℝ) (b : Parameters) (em : Emissions σ) (p : WordPair σ) :
    likelihood (geometricCount q) b em p = (1-q)*forward q (cycleWeight b em) p := by
  simp_rw [likelihood,geometricCount,forward,←tsum_mul_left,mul_assoc]

/-- `thm:dp` The geometric-count likelihood is the stopped value of the forward table. -/
theorem phased_forward {σ : Type} [Fintype σ] (q : ℝ) (hq : 0 < q ∧ q < 1)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em) :
    ∃ A B C : WordPair σ → ℝ, phased q b em A B C ∧
      ∀ w, likelihood (geometricCount q) b em w = (1 - q) * A w := by
  obtain ⟨B,C,h⟩ := phased_from_solution hq hb (forward_solves hq hb he)
  exact ⟨forward q (cycleWeight b em),B,C,h,geometric_likelihood _ _ _⟩
end OrientedBlocks
