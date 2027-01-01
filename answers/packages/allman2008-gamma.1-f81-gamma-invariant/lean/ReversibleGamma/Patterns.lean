module

public import ReversibleGamma.Analysis
public import ReversibleGamma.Defs
public import ReversibleGamma.Tricolor

@[expose] public noncomputable section

namespace ReversibleGamma

open Finset
set_option maxRecDepth 4096 in
theorem cumulative_exact (m : Part → ℝ) : cumulative (exactWeights m) = m := by
  funext i; fin_cases i <;> simp [cumulative, exactWeights] <;> ring

private theorem relabel_twice : ∀ s i, localPart s (localPart s i) = i := by decide

private theorem span_displayed (g : Geometry) (s : Split) :
    forestLength g (localPart s (displayedPart s)) = g.a+g.b+g.c+g.d := by
  rw [displayedPart, relabel_twice]; rfl

private theorem span_other (g : Geometry) {s t : Split} (h : t ≠ s) :
    forestLength g (localPart t (displayedPart s)) = g.a+g.b+g.c+g.d+g.e := by
  cases s <;> cases t <;> first | contradiction | rfl

private theorem span_all (g : Geometry) (s : Split) :
    forestLength g (localPart s 14) = g.a+g.b+g.c+g.d+g.e := by cases s <;> rfl

private def index : Reading → Part
  | .empty => 0
  | .left => 1
  | .right => 6
  | .both => 9
  | .cross => 2
  | .leftTriple => 7
  | .rightTriple => 10
  | .allFour => 14

private theorem span_index (g : Geometry) (i : Reading) : forestLength g (index i) = span g i := by
  cases i <;> simp [forestLength, index, span] <;> ring

private theorem no_edge (r k : Rates) (g h : Geometry) {s t : Split} (hne : s ≠ t)
    (eq : moments r g s = moments k h t) : g.e = 0 := by
  have e₁ := congrFun eq (displayedPart s)
  have e₂ := congrFun eq 14
  simp only [moments, span_displayed, span_other h (Ne.symm hne)] at e₁
  simp only [moments, span_all] at e₂
  have e₃ := e₁.trans e₂.symm
  unfold survival at e₃
  have hpow := mul_left_cancel₀ (sub_pos.mpr r.mass_lt_one).ne' (add_left_cancel e₃)
  have h₄ : 0 < g.a+g.b+g.c+g.d := by linarith [g.a_nn,g.b_pos,g.c_nn,g.d_pos]
  have hlen := (Real.rpow_left_inj (by linarith) (by linarith [g.e_nonneg])
    (neg_ne_zero.mpr r.shape_pos.ne')).mp hpow
  linarith

private theorem from_moments (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : moments r g s = moments k h t) :
    s = t ∧ r = k ∧ g = h := by
  have hst : s = t := by
    by_contra hn
    exact hn ((hs (no_edge r k g h hn eq)).trans (ht (no_edge k r h g (Ne.symm hn) eq.symm)).symm)
  subst t
  refine ⟨rfl, readings_injective r k g h ?_⟩
  funext i
  simpa [moments, readings, relabel_twice, span_index] using congrFun eq (localPart s (index i))

section Colors
variable {S : Type*} [DecidableEq S]

private theorem triangular : ∀ i j : Part, i < j → ∃ l, rep i l ≠ rep i (rep j l) := by decide

private theorem zero_above (π : S → ℝ) (colors : Leaf ↪ S) {i j : Part} (h : i < j) :
    colorKernel π j (colors ∘ rep i) = 0 := by
  obtain ⟨l, hl⟩ := triangular i j h
  have hj : rep j l ≠ l := fun e => hl (by rw [e])
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hj, hl, copied])

private theorem rep_idem : ∀ i l, rep i (rep i l) = rep i l := by decide

private theorem diagonal (π : S → ℝ) (hp : ∀ z, 0 < π z) (colors : Leaf ↪ S) (i : Part) :
    0 < colorKernel π i (colors ∘ rep i) := by
  apply Finset.prod_pos
  intro l hl
  simp only [Function.comp_apply, rep_idem, copied, ite_true]
  split <;> first | exact hp _ | norm_num

/-- Fifteen labeled patterns suffice once single-leaf frequencies are known. -/
theorem colorMix_injective (π : S → ℝ) (hp : ∀ z, 0 < π z) (colors : Leaf ↪ S)
    {v w : Part → ℝ} (eq : ∀ i, colorMix π v (colors ∘ rep i) = colorMix π w (colors ∘ rep i)) : v = w := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let K := fun j => colorKernel π j (colors ∘ rep i)
    have h : ∑ j, (v j-w j)*K j = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, K]; exact sub_eq_zero.mpr (eq i)
    rw [Finset.sum_eq_single i] at h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (diagonal π hp colors i).ne')
    · intro j _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt, sub_self, zero_mul]
      · simp [K, zero_above π colors hgt]
    · simp

variable [Fintype S]

private theorem kernel_marginal (π : S → ℝ) (hn : ∑ z, π z = 1) (j : Part) (x : S) :
    (∑ y : S, ∑ z : S, ∑ t : S, colorKernel π j ![x,y,z,t]) = π x := by
  have w (a : S) : (∑ t : S, copied t a) = 1 := by simp [copied]
  fin_cases j <;> simp [colorKernel, Fin.prod_univ_four, rep, w, ← Finset.mul_sum, hn]

private theorem sum_weights (m : Part → ℝ) : ∑ i, exactWeights m i = m 0 := by
  have h := congrFun (cumulative_exact m) 0
  simpa [cumulative, Fin.sum_univ_succ, add_assoc] using h

theorem law_marginal (π : S → ℝ) (hn : ∑ z, π z = 1) (r : Rates) (g : Geometry)
    (s : Split) (x : S) : (∑ y : S, ∑ z : S, ∑ t : S, siteLaw π r g s ![x,y,z,t]) = π x := by
  unfold siteLaw colorMix
  let w := exactWeights (moments r g s)
  change (∑ y, ∑ z, ∑ t, ∑ j, w j * colorKernel π j ![x,y,z,t]) = π x
  conv_lhs => arg 2; intro y; arg 2; intro z; rw [Finset.sum_comm]
  conv_lhs => arg 2; intro y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, kernel_marginal π hn]
  rw [← Finset.sum_mul, sum_weights]
  have h0 : forestLength g (localPart s 0) = 0 := by cases s <;> rfl
  simp [moments, h0, survival]

/-- Global quartet identifiability directly from the full labeled pattern law
on any finite alphabet containing three distinct states.  Paper `prop:equal`. -/
theorem siteLaw_injective {S : Type*} [DecidableEq S] [Fintype S] (colors : Fin 3 ↪ S) (π ρ : S → ℝ) (hp : ∀ z, 0 < π z)
    (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1) (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : siteLaw π r g s = siteLaw ρ k h t) :
    π = ρ ∧ s = t ∧ r = k ∧ g = h := by
  have hπρ : π = ρ := by
    funext x
    have hx := law_marginal π hπ r g s x
    rw [eq, law_marginal ρ hρ] at hx; exact hx.symm
  subst ρ
  have hw : exactWeights (moments r g s) = exactWeights (moments k h t) := by
    refine tricolor_mixture colors π hp _ _ ?_ eq
    obtain ⟨u,us,ut⟩ : ∃ u : Split, s ≠ u ∧ t ≠ u :=
      (by decide : ∀ i j : Split, ∃ v : Split, i ≠ v ∧ j ≠ v) s t
    have absent (v : Split) (hv : v ≠ u) (x : Geometry) (p : Rates) :
        exactWeights (moments p x v) (displayedPart u) = 0 := by
      have diff : ∀ m : Part → ℝ, exactWeights m (displayedPart u) = m (displayedPart u) - m 14 :=
        by intro m; cases u <;> rfl
      rw [diff]
      simp only [moments, span_other x hv, span_all, sub_self]
    exact ⟨u, (absent _ us _ _).trans (absent _ ut _ _).symm⟩
  have hm := congrArg cumulative hw
  simp only [cumulative_exact] at hm
  exact ⟨rfl, from_moments r k g h s t hs ht hm⟩
end Colors

end ReversibleGamma
