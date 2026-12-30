module

public import PairwiseAmbiguity.Defs
public import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

/-- `prop:gap` Compute the sharp raw wrong-split advantage. -/
theorem sharp_raw_gap (scale b : ℝ) (hscale : 0 < scale) (hb : 0 < b ∧ b < 1) :
    (∀ a, Positive a b → hammingGap scale a b ≤ scale*b) ∧
    (∀ eps > 0, ∃ a, Positive a b ∧ scale*b-eps < hammingGap scale a b) := by
  constructor
  · intro a h
    have upper (i j : Fin 4) : a i * a j < 1 :=
      (mul_lt_of_lt_one_right (h.1 i).1 (h.1 j).2).trans (h.1 i).2
    have pos (i j : Fin 4) := mul_pos (h.1 i).1 (h.1 j).1
    have le : a 0*a 2 + a 1*a 3 ≤ 1 + (a 0*a 1)*(a 2*a 3) := by
      nlinarith [mul_pos (sub_pos.mpr (upper 0 2)) (sub_pos.mpr (upper 1 3))]
    have small : b * (a 2*a 3) < 1 :=
      (mul_lt_of_lt_one_right hb.1 (upper 2 3)).trans hb.2
    apply mul_le_mul_of_nonneg_left _ hscale.le
    linarith [mul_le_mul_of_nonneg_left le hb.1.le,
      mul_lt_of_lt_one_right (pos 0 1) small, pos 2 3]
  · intro eps heps
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by norm_num)
      (show 0 < eps / (4 * scale) by positivity))
    obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
    have h := (lt_div_iff₀ (by positivity : 0 < 4 * scale)).mp ht₂
    let a (i : Fin 4) := if i.val = 0 ∨ i.val = 2 then 1 - t else t
    refine ⟨a,⟨fun i => ?_,hb⟩,?_⟩
    · unfold a
      split
      · constructor <;> linarith
      exact ⟨ht,ht₁⟩
    · have small : (1+b)*(1-t) < 2 := by nlinarith [hb.1,hb.2]
      have strict := mul_lt_mul_of_pos_left small (show 0 < 2 * scale * t by positivity)
      norm_num [hammingGap,a]
      linarith

/-- `prop:graft` Mixture equality propagates through arbitrary fixed attachments. -/
theorem graft_equality {X : Type} (arm : X → Fin 4) (path : X → ℝ)
    (within : X → X → ℝ) (R U V : Fin 4 → Fin 4 → ℝ) (w : ℝ)
    (h : ∀ i j, i ≠ j → (1-w)*R i j + w*U i j = V i j) :
    ∀ i j, (1-w)*graft arm path within R i j + w*graft arm path within U i j =
      graft arm path within V i j := by
  intro i j
  unfold graft
  by_cases he : arm i = arm j
  · simp only [he,↓reduceIte]
    ring
  simp only [he,↓reduceIte]
  linear_combination path i * path j * h _ _ he

/-- `lem:image` Positive slack expresses all strict coordinate inequalities. -/
theorem slack_pos (r : PairVector) : 0 < slack r ↔
    (∀ i, 0 < r i) ∧ r 0*r 1 < r 3 ∧ r 0*r 3 < r 1 ∧
    r 5*r 1 < r 2 ∧ r 5*r 2 < r 1 ∧ r 1*r 4 < r 0*r 5 := by
  simp only [slack,lt_min_iff,sub_pos]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2,h3,h4,h5⟩,hs⟩
    exact ⟨by intro i; fin_cases i <;> assumption,hs⟩
  · rintro ⟨hp,hs⟩
    exact ⟨⟨⟨hp 0,hp 1⟩,hp 2,hp 3,hp 4,hp 5⟩,hs⟩

@[simp] theorem pair0 (a : Fin 4 → ℝ) (b : ℝ) :
    fidelity .ab_cd a b 0 = a 0 * a 1 := by
  change _ * (1 : ℝ) = _
  exact mul_one _

@[simp] theorem pair1 (a : Fin 4 → ℝ) (b : ℝ) :
    fidelity .ab_cd a b 1 = a 0 * a 2 * b := by
  rfl

@[simp] theorem pair2 (a : Fin 4 → ℝ) (b : ℝ) :
    fidelity .ab_cd a b 2 = a 0 * a 3 * b := by
  rfl

@[simp] theorem pair3 (a : Fin 4 → ℝ) (b : ℝ) :
    fidelity .ab_cd a b 3 = a 1 * a 2 * b := by
  rfl

@[simp] theorem pair4 (a : Fin 4 → ℝ) (b : ℝ) :
    fidelity .ab_cd a b 4 = a 1 * a 3 * b := by
  rfl

@[simp] theorem pair5 (a : Fin 4 → ℝ) (b : ℝ) :
    fidelity .ab_cd a b 5 = a 2 * a 3 := by
  change _ * (1 : ℝ) = _
  exact mul_one _

/-- `lem:channel` Positive edge fidelities give pair entries strictly between zero and one. -/
theorem fidelity_range (s : Split) (a : Fin 4 → ℝ) (b : ℝ) (h : Positive a b)
    (i : Fin 6) : 0 < fidelity s a b i ∧ fidelity s a b i < 1 := by
  have ha := h.1 (leftTaxon i)
  have hb := h.1 (rightTaxon i)
  have hl := mul_pos ha.1 hb.1
  have hu := (mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2
  simp only [fidelity]
  split
  · simpa using And.intro hl hu
  · exact ⟨mul_pos hl h.2.1,(mul_lt_of_lt_one_right hl h.2.2).trans hu⟩

private theorem image_forward (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    0 < slack (fidelity .ab_cd a b) ∧
    fidelity .ab_cd a b 1 * fidelity .ab_cd a b 4 =
    fidelity .ab_cd a b 2 * fidelity .ab_cd a b 3 := by
  refine ⟨(slack_pos _).mpr ⟨fun i => (fidelity_range _ _ _ ha i).1,?_⟩, by simp; ring⟩
  have hsq (i) : a i * a i < 1 :=
    (mul_lt_of_lt_one_right (ha.1 i).1 (ha.1 i).2).trans (ha.1 i).2
  have hbb := (mul_lt_of_lt_one_right ha.2.1 ha.2.2).trans ha.2.2
  have p (i) := (ha.1 i).1
  have hp := ha.2.1
  have h0 := p 0
  have h1 := p 1
  have h2 := p 2
  have h3 := p 3
  simp only [pair0,pair1,pair2,pair3,pair4,pair5]
  exact ⟨by linarith [mul_lt_of_lt_one_right (show 0 < a 1 * a 2 * b by positivity) (hsq 0)],
    by linarith [mul_lt_of_lt_one_right (show 0 < a 0 * a 2 * b by positivity) (hsq 1)],
    by linarith [mul_lt_of_lt_one_right (show 0 < a 0 * a 3 * b by positivity) (hsq 2)],
    by linarith [mul_lt_of_lt_one_right (show 0 < a 0 * a 2 * b by positivity) (hsq 3)],
    by linarith [mul_lt_of_lt_one_right (show 0 < a 0*a 1*(a 2*a 3) by positivity) hbb]⟩

private theorem square_root {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r < s) :
    0 < Real.sqrt (r/s) ∧ Real.sqrt (r/s) < 1 :=
  ⟨Real.sqrt_pos_of_pos (div_pos hr hs), (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa using (div_lt_one hs).mpr h)⟩

/-- `lem:image` Characterize the positive quartet image by slack and a cross identity. -/
theorem quartet_pair_image (r : PairVector) :
    Image .ab_cd r ↔ 0 < slack r ∧ r 1*r 4 = r 2*r 3 := by
  constructor
  · rintro ⟨a,b,ha,rfl⟩
    exact image_forward a b ha
  rintro ⟨hs,he⟩
  obtain ⟨hp,h0,h1,h2,h3,hb⟩ := (slack_pos r).mp hs
  let a : Fin 4 → ℝ := ![Real.sqrt (r 0*r 1/r 3), Real.sqrt (r 0*r 3/r 1),
    Real.sqrt (r 5*r 1/r 2), Real.sqrt (r 5*r 2/r 1)]
  let b := Real.sqrt (r 2*r 3/(r 0*r 5))
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p4 := hp 4
  have p5 := hp 5
  have ha : Positive a b := by
    rw [he] at hb
    refine ⟨fun i => ?_,square_root (by positivity) (by positivity) hb⟩
    fin_cases i
    · exact square_root (by positivity) p3 h0
    · exact square_root (by positivity) p1 h1
    · exact square_root (by positivity) p2 h2
    · exact square_root (by positivity) p1 h3
  refine ⟨a,b,ha,?_⟩
  have a0 : a 0 ^ 2 = r 0*r 1/r 3 := Real.sq_sqrt (by positivity)
  have a1 : a 1 ^ 2 = r 0*r 3/r 1 := Real.sq_sqrt (by positivity)
  have a2 : a 2 ^ 2 = r 5*r 1/r 2 := Real.sq_sqrt (by positivity)
  have a3 : a 3 ^ 2 = r 5*r 2/r 1 := Real.sq_sqrt (by positivity)
  have bs : b ^ 2 = r 2*r 3/(r 0*r 5) := Real.sq_sqrt (by positivity)
  funext i
  apply (sq_eq_sq₀ (fidelity_range _ _ _ ha i).1.le (hp i).le).mp
  fin_cases i <;> norm_num [mul_pow,a0,a1,a2,a3,bs] <;> field_simp
  rw [mul_comm, ← mul_pow,← he,mul_pow]

/-- `lem:image` Invert the pair map to recover the edge squares. -/
theorem parameter_squares (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b)
    (r : PairVector) (hr : fidelity .ab_cd a b = r) :
    a 0 ^ 2 = r 0*r 1/r 3 ∧ a 1 ^ 2 = r 0*r 3/r 1 ∧
    a 2 ^ 2 = r 5*r 1/r 2 ∧ a 3 ^ 2 = r 5*r 2/r 1 ∧ b ^ 2 = r 1*r 4/(r 0*r 5) := by
  subst r
  have p0 := (ha.1 0).1
  have p1 := (ha.1 1).1
  have p2 := (ha.1 2).1
  have p3 := (ha.1 3).1
  have pb := ha.2.1
  simp only [pair0,pair1,pair2,pair3,pair4,pair5]
  exact ⟨by field_simp, by field_simp, by field_simp, by field_simp, by field_simp⟩

end PairwiseAmbiguity
