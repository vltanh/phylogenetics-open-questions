module

public import ThinBinets.Lift
public import ThinBinets.Compiling
public import ThinBinets.Blowup
public import ThinBinets.LocalGap

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X F : Type} [Fintype X] [Field F] [Fintype F] {K k : ℕ}

theorem prices (hk : 0 < k) (hK : 0 < K)
    (h : 6*(k:ℝ)*(FieldSize X)^2 ≤ K) (p : 4*(K:ℝ)^10 ≤ FieldSize F) :
    4 ≤ FieldSize F * (1/(K:ℝ)^5)^2 ∧ price K (1/(K:ℝ)^5) X F ≤ 1/(k:ℝ) := by
  have pk : 0 < (K:ℝ) := by exact_mod_cast hK
  have pk' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have pp : 0 < FieldSize F := field_pos F
  constructor
  · field_simp
    exact p
  have pl : (K:ℝ)^5 ≤ FieldSize F := by
    have := pow_le_pow_right₀ pk' (show 5 ≤ 10 by decide)
    linarith [show (0:ℝ) ≤ (K:ℝ)^10 by positivity]
  have e : errorRate (1/(K:ℝ)^5) F ≤ 2/(K:ℝ)^5 := by
    unfold errorRate
    rw [show 2 / (K : ℝ)^5 = 1 / (K:ℝ)^5 + 1 / (K:ℝ)^5 by ring]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) pl)
  have tt : (K:ℝ)^4 * errorRate (1/(K:ℝ)^5) F + 4 / (K:ℝ) ≤ 6 / (K:ℝ) := by
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left e
      (by positivity : (0:ℝ) ≤ (K:ℝ)^4)) _) ?_
    field_simp
    norm_num
  refine le_trans (mul_le_mul_of_nonneg_left tt (sq_nonneg (FieldSize X))) ?_
  field_simp
  linarith

/-- `thm:gap` Every rounded palette converts the weighted promise gap to a thin unweighted one. -/
theorem thin_gap {M J : Type} [Fintype M] [Fintype J]
    {p : Probe M} (mix : p.Mixes k) (B : Batch M X J) {r : X → ℕ} (hr : Injective r)
    (hk : 0 < k) (hK : 0 < K) (h : 6*(k:ℝ)*(FieldSize X)^2 ≤ K)
    (sz : 4*(K:ℝ)^10 ≤ FieldSize F) :
    (∃ m : Paint X F, ∀ x y, rounded (compiled r B p x y) (m x y)) ∧
    ∀ m : Paint X F, (∀ x y, rounded (compiled r B p x y) (m x y)) →
    SparseSet (blow m) ∧
    ((∃ f t, 1 - 1/(k:ℝ) ≤ B.payoff p k f t) →
        ∃ s, FieldSize (Cloud F)^2 * (1 - 3/(k:ℝ)) ≤ score (blow m) s) ∧
    ((∀ f : X → ℕ, Injective f → ∃ t, B.payoff p k f t ≤ 3/(k:ℝ)) →
        ∀ s, score (blow m) s ≤ FieldSize (Cloud F)^2 * (1/3 + 14/(k:ℝ))) := by
  obtain ⟨a,e⟩ := compile_tests hr B p
  constructor
  · have m (x y : X) := palette F (compiled r B p x y) (a x y).1 (a x y).2.1
    choose c t using m
    exact ⟨c,t⟩
  intro m close
  obtain ⟨big,cost⟩ := prices hk hK h sz
  have diff (s : Plan (X × Cloud F)) :=
    abs_le.mp ((distortion (by positivity) big (triangular_bounded a) close hK s).trans
      (mul_le_mul_of_nonneg_left cost (sq_nonneg _)))
  refine ⟨sparse_blow a close,?_,?_⟩
  · rintro ⟨f,t,y⟩
    let s := t.triangle.pull (Prod.fst (α:=X) (β:=Cloud F))
    refine ⟨s,?_⟩
    have cut : 1 - 2/(k:ℝ) ≤ B.value p t.triangle := by
      have e' := completeness B p k f t
      simp only [div_eq_mul_inv] at e' y ⊢
      linarith only [y,e']
    have lift := lift_plan (Cloud F) (compiled r B p) t.triangle
    rw [e] at lift
    have up := mul_le_mul_of_nonneg_left cut (sq_nonneg (FieldSize (Cloud F)))
    have d := (diff s).1
    unfold s at d ⊢
    rw [lift] at d
    simp only [div_eq_mul_inv] at d up ⊢
    linarith only [d,up]
  intro no s
  have z (x c) : compiled r B p x x c = 0 :=
    ((a x x).2.2.resolve_left (lt_irrefl _)) c
  obtain ⟨u,down⟩ := project_plan z s
  rw [e] at down
  have low := down.trans (mul_le_mul_of_nonneg_left (soundness mix hk B no u) (sq_nonneg _))
  have d := (diff s).2
  simp only [div_eq_mul_inv] at d low ⊢
  linarith only [d,low]

end
end ThinBinets
