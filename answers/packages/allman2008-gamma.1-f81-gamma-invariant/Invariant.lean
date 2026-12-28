import Model

/-! Invariant sites may draw their common state from their own distribution. -/
namespace F81
open Finset
section
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The added mass on constant patterns is p times the difference of the
invariant-class and variable-class frequencies. -/
noncomputable def separateLaw (π η : S → ℝ) (r : Rates) (g : Geometry) (s : Split) (x : Leaf → S) :=
  siteLaw π r g s x + if ∀ l, x l = x 0 then r.p * (η (x 0) - π (x 0)) else 0

private theorem kernel_offdiag (π : S → ℝ) (hn : ∑ z, π z = 1) (j : Part) {x y : S} (h : x ≠ y) :
    (∑ z : S, ∑ t : S, colorKernel π j ![x,y,z,t]) =
      if rep j 1 = 1 then π x * π y else 0 := by
  fin_cases j <;> simp [colorKernel, Fin.prod_univ_four, rep, ← Finset.mul_sum, hn, Ne.symm h]

private theorem pair_weight (m : Part → ℝ) :
    (∑ j : Part, if rep j 1 = 1 then exactWeights m j else 0) = m 0-m 1 := by
  simp [Fin.sum_univ_succ, rep, exactWeights]; ring

private theorem offdiag (π η : S → ℝ) (hn : ∑ z, π z = 1) (r : Rates) (g : Geometry)
    (s : Split) {x y : S} (h : x ≠ y) : (∑ z : S, ∑ t : S, separateLaw π η r g s ![x,y,z,t]) =
    (1-moments r g s 1) * (π x * π y) := by
  have hnc (z t : S) : ¬∀ l : Leaf, (![x,y,z,t] : Leaf → S) l = ![x,y,z,t] 0 :=
    fun hh => h (hh 1).symm
  simp only [separateLaw, if_neg (hnc _ _), add_zero, siteLaw, colorMix]
  conv_lhs => arg 2; intro z; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, kernel_offdiag π hn _ h]
  have factor (j : Part) : exactWeights (moments r g s) j *
      (if rep j 1 = 1 then π x * π y else 0) =
      (if rep j 1 = 1 then exactWeights (moments r g s) j else 0) * (π x * π y) := by
    split <;> simp
  simp_rw [factor]; rw [← Finset.sum_mul, pair_weight]
  have h0 : forestLength g (localPart s 0) = 0 := by cases s <;> rfl
  simp [moments, h0, survival]

private theorem differ_pos (r : Rates) (g : Geometry) (s : Split) : 0 < 1-moments r g s 1 := by
  have ht : 0 < forestLength g (localPart s 1) := by
    cases s <;> simp [localPart, forestLength] <;> linarith [g.a_pos,g.b_pos,g.c_pos,g.d_pos,g.e_nonneg]
  have hs := Real.rpow_lt_rpow_of_neg zero_lt_one (show 1 < 1+forestLength g (localPart s 1) by linarith)
    (show -r.shape < 0 by linarith [r.shape_pos])
  rw [Real.one_rpow] at hs
  unfold moments survival
  nlinarith [mul_pos (sub_pos.mpr r.mass_lt_one) (sub_pos.mpr hs)]

omit [Fintype S] in
private theorem third (colors : Leaf ↪ S) (x y : S) : ∃ z, z ≠ x ∧ z ≠ y := by
  by_contra! h
  have alt (z : S) : z = x ∨ z = y := by
    by_cases hz : z = x
    · exact Or.inl hz
    · exact Or.inr (h z hz)
  have h01 : colors 0 ≠ colors 1 := fun e => (by decide : (0:Leaf) ≠ 1) (colors.injective e)
  have h02 : colors 0 ≠ colors 2 := fun e => (by decide : (0:Leaf) ≠ 2) (colors.injective e)
  have h12 : colors 1 ≠ colors 2 := fun e => (by decide : (1:Leaf) ≠ 2) (colors.injective e)
  rcases alt (colors 0) with h0 | h0 <;> rcases alt (colors 1) with h1 | h1 <;>
    rcases alt (colors 2) with h2 | h2
  all_goals first | exact h01 (h0.trans h1.symm) | exact h02 (h0.trans h2.symm) | exact h12 (h1.trans h2.symm)

private theorem frequencies (colors : Leaf ↪ S) (π ρ : S → ℝ) (hπ : ∑ z, π z = 1)
    (hρ : ∑ z, ρ z = 1) (πpos : ∀ x, 0 < π x) {c k : ℝ} (hc : 0 < c)
    (h : ∀ x y, x ≠ y → c * (π x * π y) = k * (ρ x * ρ y)) : π = ρ := by
  have ratio (x y : S) : π x * ρ y = π y * ρ x := by
    obtain ⟨z,hx,hy⟩ := third colors x y
    apply mul_left_cancel₀ (mul_pos hc (πpos z)).ne'
    linear_combination (ρ y) * h x z hx.symm - (ρ x) * h y z hy.symm
  funext x
  have hr : (∑ y, π x * ρ y) = ∑ y, π y * ρ x := Finset.sum_congr rfl (fun y _ => ratio x y)
  simpa [← Finset.mul_sum, ← Finset.sum_mul, hπ, hρ] using hr

private theorem offset_marginal (π η : S → ℝ) (hn : ∑ z, π z = 1) (r : Rates) (g : Geometry)
    (s : Split) (x : S) : (∑ y : S, ∑ z : S, ∑ t : S, separateLaw π η r g s ![x,y,z,t]) =
    π x + r.p * (η x - π x) := by
  simp only [separateLaw, Finset.sum_add_distrib, law_marginal π hn]
  congr 1
  simp [Fin.forall_fin_succ, ite_and]

/-- Identifiability with a separate invariant-site composition, modulo the
unobservable composition of a class of zero mass. -/
theorem separateLaw_injective (colors : Leaf ↪ S) (π ρ η ξ : S → ℝ) (hp : ∀ x, 0 < π x)
    (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1) (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : separateLaw π η r g s = separateLaw ρ ξ k h t) :
    π = ρ ∧ s = t ∧ r = k ∧ g = h ∧ (r.p ≠ 0 → η = ξ) := by
  have eπ : π = ρ := by
    apply frequencies colors π ρ hπ hρ hp (differ_pos r g s) (k := 1-moments k h t 1)
    intro x y hxy
    rw [← offdiag π η hπ r g s hxy, eq, offdiag ρ ξ hρ k h t hxy]
  subst ρ
  have eo (x : S) : r.p * (η x - π x) = k.p * (ξ x - π x) := by
    have hx := offset_marginal π η hπ r g s x
    rw [eq, offset_marginal π ξ hπ k h t] at hx
    exact (add_left_cancel hx).symm
  have ee : siteLaw π r g s = siteLaw π k h t := by
    funext x; have hx := congrFun eq x
    unfold separateLaw at hx; rw [eo (x 0)] at hx; exact add_right_cancel hx
  obtain ⟨_,st,rk,gh⟩ := siteLaw_injective colors π π hp hπ hπ r k g h s t hs ht ee
  refine ⟨rfl,st,rk,gh,?_⟩
  intro hn; subst k; funext x; exact sub_left_inj.mp (mul_left_cancel₀ hn (eo x))

/-- The off-diagonal joint probability of any fixed distinct pair of states at
leaves at scaled distance d. An invariant site contributes zero. -/
noncomputable def pairOff (π : S → ℝ) (r : Rates) (x y : S) (d : ℝ) :=
  (1-survival r.p r.shape d) * (π x * π y)

/-- One quartet fixes the shared parameters. One discordant state-pair probability
per taxon pair then fixes an arbitrary-size matrix of scaled path lengths. -/
theorem quartet_and_pairs {X : Type*} (colors : Leaf ↪ S) (π ρ η ξ : S → ℝ)
    (hp : ∀ x, 0 < π x) (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1)
    (r k : Rates) (g h : Geometry) (s t : Split) (hs : Canonical g s) (ht : Canonical h t)
    (eq : separateLaw π η r g s = separateLaw ρ ξ k h t)
    (D E : X → X → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hE : ∀ i j, 0 ≤ E i j)
    (pairs : ∀ i j, pairOff π r (colors 0) (colors 1) (D i j) =
      pairOff ρ k (colors 0) (colors 1) (E i j)) :
    π = ρ ∧ r = k ∧ D = E ∧ (r.p ≠ 0 → η = ξ) := by
  obtain ⟨eπ,_,er,_,eη⟩ := separateLaw_injective colors π ρ η ξ hp hπ hρ r k g h s t hs ht eq
  subst ρ; subst k
  refine ⟨rfl,rfl,?_,eη⟩
  funext i j
  have h₁ := mul_right_cancel₀ (mul_pos (hp (colors 0)) (hp (colors 1))).ne' (pairs i j)
  have h₂ : survival r.p r.shape (D i j) = survival r.p r.shape (E i j) := by linarith
  unfold survival at h₂
  have h₃ := mul_left_cancel₀ (sub_pos.mpr r.mass_lt_one).ne' (add_left_cancel h₂)
  have h₄ := (Real.rpow_left_inj (by linarith [hD i j]) (by linarith [hE i j])
    (neg_ne_zero.mpr r.shape_pos.ne')).mp h₃
  linarith
end
end F81
