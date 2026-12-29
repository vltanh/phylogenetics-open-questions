import Quartet

/-! The equal-input coloring map on a labeled quartet. The 15 partitions
are indexed in decreasing order of their number of blocks. -/
namespace F81
open Finset
abbrev Part := Fin 15
abbrev Leaf := Fin 4

/-- Each leaf maps to the first leaf in its block. -/
def rep : Part → Leaf → Leaf :=
  ![![0, 1, 2, 3],
    ![0, 0, 2, 3],
    ![0, 1, 0, 3],
    ![0, 1, 1, 3],
    ![0, 1, 2, 0],
    ![0, 1, 2, 1],
    ![0, 1, 2, 2],
    ![0, 0, 0, 3],
    ![0, 0, 2, 0],
    ![0, 0, 2, 2],
    ![0, 1, 0, 0],
    ![0, 1, 0, 1],
    ![0, 1, 1, 0],
    ![0, 1, 1, 1],
    ![0, 0, 0, 0]]

/-- The exact cluster-partition weights from the connectivity moments,
by Möbius inversion on the four-element partition lattice. -/
def exactWeights (m : Part → ℝ) : Part → ℝ :=
  ![m 0 - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 + 2 * m 7 + 2 * m 8 + m 9 + 2 * m 10 + m 11 + m 12 + 2 * m 13 - 6 * m 14,
    m 1 - m 7 - m 8 - m 9 + 2 * m 14,
    m 2 - m 7 - m 10 - m 11 + 2 * m 14,
    m 3 - m 7 - m 12 - m 13 + 2 * m 14,
    m 4 - m 8 - m 10 - m 12 + 2 * m 14,
    m 5 - m 8 - m 11 - m 13 + 2 * m 14,
    m 6 - m 9 - m 10 - m 13 + 2 * m 14,
    m 7 - m 14,
    m 8 - m 14,
    m 9 - m 14,
    m 10 - m 14,
    m 11 - m 14,
    m 12 - m 14,
    m 13 - m 14,
    m 14]

/-- Summation over all coarsenings. -/
def cumulative (m : Part → ℝ) : Part → ℝ :=
  ![m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14,
    m 1 + m 7 + m 8 + m 9 + m 14,
    m 2 + m 7 + m 10 + m 11 + m 14,
    m 3 + m 7 + m 12 + m 13 + m 14,
    m 4 + m 8 + m 10 + m 12 + m 14,
    m 5 + m 8 + m 11 + m 13 + m 14,
    m 6 + m 9 + m 10 + m 13 + m 14,
    m 7 + m 14,
    m 8 + m 14,
    m 9 + m 14,
    m 10 + m 14,
    m 11 + m 14,
    m 12 + m 14,
    m 13 + m 14,
    m 14]

set_option maxRecDepth 4096 in
theorem cumulative_exact (m : Part → ℝ) : cumulative (exactWeights m) = m := by
  funext i; fin_cases i <;> simp [cumulative, exactWeights] <;> ring

inductive Split | ab | ac | ad deriving DecidableEq, Fintype

/-- Reindex the partition into the canonical local split order. -/
def localPart : Split → Part → Part
  | .ab => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  | .ac => ![0, 2, 1, 3, 4, 6, 5, 7, 10, 11, 8, 9, 12, 13, 14]
  | .ad => ![0, 4, 2, 6, 1, 5, 3, 10, 8, 12, 7, 11, 9, 13, 14]

private theorem relabel_twice : ∀ s i, localPart s (localPart s i) = i := by decide

/-- Length of the union of the minimal subtrees joining the blocks. -/
def forestLength (g : Geometry) : Part → ℝ :=
  ![0,
    g.a+g.b,
    g.a+g.c+g.e,
    g.b+g.c+g.e,
    g.a+g.d+g.e,
    g.b+g.d+g.e,
    g.c+g.d,
    g.a+g.b+g.c+g.e,
    g.a+g.b+g.d+g.e,
    g.a+g.b+g.c+g.d,
    g.a+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e,
    g.b+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e]

/-- The split's two-cherry partition, in global coordinates. -/
def displayedPart (s : Split) : Part := localPart s 9

private theorem span_displayed (g : Geometry) (s : Split) :
    forestLength g (localPart s (displayedPart s)) = g.a+g.b+g.c+g.d := by
  rw [displayedPart, relabel_twice]; rfl

private theorem span_other (g : Geometry) {s t : Split} (h : t ≠ s) :
    forestLength g (localPart t (displayedPart s)) = g.a+g.b+g.c+g.d+g.e := by
  cases s <;> cases t <;> first | contradiction | rfl

private theorem span_all (g : Geometry) (s : Split) :
    forestLength g (localPart s 14) = g.a+g.b+g.c+g.d+g.e := by cases s <;> rfl

noncomputable def moments (r : Rates) (g : Geometry) (s : Split) (i : Part) :=
  survival r.p r.shape (forestLength g (localPart s i))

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

/-- A star uses the first split as its unique encoding. -/
def Canonical (g : Geometry) (s : Split) := g.e = 0 → s = .ab

private theorem no_edge (r k : Rates) (g h : Geometry) {s t : Split} (hne : s ≠ t)
    (eq : moments r g s = moments k h t) : g.e = 0 := by
  have e₁ := congrFun eq (displayedPart s)
  have e₂ := congrFun eq 14
  simp only [moments, span_displayed, span_other h (Ne.symm hne)] at e₁
  simp only [moments, span_all] at e₂
  have e₃ := e₁.trans e₂.symm
  unfold survival at e₃
  have hpow := mul_left_cancel₀ (sub_pos.mpr r.mass_lt_one).ne' (add_left_cancel e₃)
  have h₄ : 0 < g.a+g.b+g.c+g.d := by linarith [g.a_pos,g.b_pos,g.c_pos,g.d_pos]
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

/-- One independent draw per cluster. Leaves in the same cluster must agree. -/
def colorKernel (π : S → ℝ) (j : Part) (x : Leaf → S) :=
  ∏ l : Leaf, if rep j l = l then π (x l) else if x l = x (rep j l) then 1 else 0

noncomputable def colorMix (π : S → ℝ) (w : Part → ℝ) (x : Leaf → S) :=
  ∑ j, w j * colorKernel π j x

private theorem triangular : ∀ i j : Part, i < j → ∃ l, rep i l ≠ rep i (rep j l) := by decide

private theorem zero_above (π : S → ℝ) (colors : Leaf ↪ S) {i j : Part} (h : i < j) :
    colorKernel π j (colors ∘ rep i) = 0 := by
  obtain ⟨l, hl⟩ := triangular i j h
  have hj : rep j l ≠ l := fun e => hl (by rw [e])
  have hh := fun (eq : colors (rep i l) = colors (rep i (rep j l))) => hl (colors.injective eq)
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hj, Function.comp_def, hh, hl])

private theorem rep_idem : ∀ i l, rep i (rep i l) = rep i l := by decide

private theorem diagonal (π : S → ℝ) (hp : ∀ z, 0 < π z) (colors : Leaf ↪ S) (i : Part) :
    0 < colorKernel π i (colors ∘ rep i) := by
  apply Finset.prod_pos
  intro l hl
  simp only [Function.comp_apply, rep_idem, if_true]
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

/-- The marginalized site-pattern map, with shared frequencies for the
variable and invariant classes. -/
noncomputable def siteLaw (π : S → ℝ) (r : Rates) (g : Geometry) (s : Split) :=
  colorMix π (exactWeights (moments r g s))

variable [Fintype S]

private theorem kernel_marginal (π : S → ℝ) (hn : ∑ z, π z = 1) (j : Part) (x : S) :
    (∑ y : S, ∑ z : S, ∑ t : S, colorKernel π j ![x,y,z,t]) = π x := by
  fin_cases j <;> simp [colorKernel, Fin.prod_univ_four, rep, ← Finset.mul_sum, hn]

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
on any finite alphabet containing four distinct states. -/
theorem siteLaw_injective (colors : Leaf ↪ S) (π ρ : S → ℝ) (hp : ∀ z, 0 < π z)
    (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1) (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : siteLaw π r g s = siteLaw ρ k h t) :
    π = ρ ∧ s = t ∧ r = k ∧ g = h := by
  have hπρ : π = ρ := by
    funext x
    have hx := law_marginal π hπ r g s x
    rw [eq, law_marginal ρ hρ] at hx; exact hx.symm
  subst ρ
  have hw := colorMix_injective π hp colors (fun i => congrFun eq (colors ∘ rep i))
  have hm := congrArg cumulative hw
  simp only [cumulative_exact] at hm
  exact ⟨rfl, from_moments r k g h s t hs ht hm⟩
end Colors
end F81

namespace F81
open Finset

/-- Multilinear moment of a conditional coloring of partition j. The four fixed
leaf functions are f,f,g,g, in this order. -/
noncomputable def blockContrast {S : Type*} [Fintype S] (π f g : S → ℝ) (j : Part) :=
  ∏ k : Leaf, if rep j k = k then
    ∑ z : S, π z * ∏ l : Leaf, if rep j l = k then (if l < 2 then f z else g z) else 1
    else 1

/-- Centered, disjoint-support contrasts isolate an exact two-pair partition. -/
theorem contrast_dual {S : Type*} [Fintype S] (π f g : S → ℝ)
    (hf : ∑ z, π z * f z = 0) (hg : ∑ z, π z * g z = 0)
    (hd : ∀ z, f z * g z = 0) (j : Part) : blockContrast π f g j =
    if j = 9 then (∑ z, π z * (f z * f z)) * (∑ z, π z * (g z * g z)) else 0 := by
  have h0 (z) : f z * (g z * g z) = 0 := by rw [← mul_assoc, hd, zero_mul]
  have h1 (z) : f z * (f z * (g z * g z)) = 0 := by rw [h0, mul_zero]
  fin_cases j <;> simp [blockContrast, Fin.prod_univ_four, rep, hf, hg, hd, h0, h1, mul_assoc]

/-- A certified strict sign, with the pairing and all-four probabilities enclosed, determines the split. -/
theorem split_of_separated_moments (r : Rates) (g : Geometry) (trueSplit proposed : Split)
    {lo hi : ℝ} (hl : lo ≤ moments r g trueSplit (displayedPart proposed))
    (hu : moments r g trueSplit 14 ≤ hi) (gap : hi < lo) : trueSplit = proposed := by
  by_contra hn
  simp only [moments, span_other g hn, span_all] at hl hu
  linarith
end F81
