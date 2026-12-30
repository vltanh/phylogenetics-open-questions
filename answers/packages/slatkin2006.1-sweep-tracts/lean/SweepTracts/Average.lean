module

public import SweepTracts.Flow
public import SweepTracts.Growth

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


private theorem row_bad_nonneg (n m : ℕ) (r u : ℝ) (K : ℕ → ℕ) (c : Bool) (i j : ℕ) :
    0 ≤ rareThenLarge n m r u K c i j := by
  unfold rareThenLarge
  split <;> norm_num

private theorem bad_nonneg (n B m : ℕ) (r u : ℝ) (K : ℕ → ℕ) :
    0 ≤ violations n B m r u K := by
  exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => row_bad_nonneg _ _ _ _ _ _ _ _

private theorem bad_small (n B m : ℕ) (r u : ℝ) (K : ℕ → ℕ)
    (h : violations n B m r u K < 1) (c : Bool) (i : ℕ) (hi : i ≤ B)
    (hr : proportion n c (K i) ≤ r) (j : ℕ) (hj : j ≤ i) (hm : i ≤ j+2*m) :
    proportion n c (K j) ≤ u := by
  by_contra! hu
  have h₁ : ∀ c i, 0 ≤ ∑ j ∈ Finset.range (B+1), rareThenLarge n m r u K c i j :=
    fun _ _ => Finset.sum_nonneg fun _ _ => row_bad_nonneg ..
  have h₂ := Finset.single_le_sum (s := Finset.range (B+1))
    (fun j _ => row_bad_nonneg n m r u K c i j)
    (show j ∈ Finset.range (B+1) by rw [Finset.mem_range]; omega)
  have h₃ := Finset.single_le_sum (s := Finset.range (B+1))
    (fun i _ => h₁ c i) (show i ∈ Finset.range (B+1) by rw [Finset.mem_range]; omega)
  have h₄ := Finset.single_le_sum (s := Finset.univ) (fun c _ => Finset.sum_nonneg
    (s := Finset.range (B+1)) fun i _ => h₁ c i) (Finset.mem_univ c)
  have h₅ := (h₂.trans (h₃.trans h₄)).trans_lt h
  simp [rareThenLarge,hj,hm,hr,hu] at h₅

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

private theorem path_cost (B m k : ℕ) (hk : B ≤ k*m) (t u R : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hR : 0 < R)
    (g : ℕ → A → Bool) (hg : compatible B g)
    (x y : A) (hxy : x ≠ y) (K : ℕ → ℕ)
    (hf : ∀ c, ∀ i ≤ B, frequency (g i) c = proportion (Fintype.card A) c (K i)) :
    1 - selectedFailure t g B x y ≤ 2*k*blockCost m t u (1/R)
      + violations (Fintype.card A) B m (R/Fintype.card A) u K := by
  let n := Fintype.card A
  by_cases he : violations n B m (R/n) u K < 1
  · refine le_trans (sweep_upper B m k hk t u R ht ht' hu hR g hg ?_ x y hxy)
      (le_add_of_nonneg_right (bad_nonneg ..))
    intro c i hi hr j hj hm
    dsimp only at hr ⊢
    rw [hf c j (by omega)]
    rw [hf c i hi] at hr
    exact bad_small _ _ _ _ _ _ he c i hi hr j hj hm
  have hh : 0 ≤ selectedFailure t g B x y := by
    unfold selectedFailure
    rw [← alive_distinct _ _ _ _ hxy]
    refine le_trans (le_of_eq (alive_zero (trial t g) x y B).symm) ?_
    exact alive_mono _ _ _ _ (fun i hi =>
      selected_stochastic t (g i) (g (i+1)) ht ht' (hg.2 _ hi)) _ _ (fun _ _ => zero_le_one)
  have hco : 0 ≤ 2*k*blockCost m t u (1/R) := by unfold blockCost; positivity
  exact le_trans (sub_le_self _ hh) ((le_of_not_gt he).trans (le_add_of_nonneg_left hco))

/-- `thm:window` Upper bound on the normalized excess conditioned on timely fixation. -/
theorem gain_upper (B m k : ℕ) (hk : B ≤ k*m) (t u R : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 < u) (hR : 0 < R)
    (w v q : ℝ) (hw : 1 < w) (hv : 0 < v) (hv' : v ≤ 1)
    (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (g : Ω → ℕ → A → Bool) (x y : Ω → A)
    (hn : 0 < Fintype.card A) (h : countLaw (Fintype.card A) B w μ K)
    (hq : 0 < q) (hp : q ≤ generation (Fintype.card A) w B (Fintype.card A))
    (hg : ∀ o, K o 0 = Fintype.card A → compatible B (g o) ∧ x o ≠ y o ∧
      ∀ c, ∀ i ≤ B, frequency (g o i) c = proportion (Fintype.card A) c (K o i)) :
    residualGain B μ K g x y t v * v^B ≤ 2*k*t^m + remainder (Fintype.card A) B m k w R u q := by
  let n := Fintype.card A
  let ν := fixedWeight n μ K
  let f o := selectedFailure t (g o) B (x o) (y o)
  let r := R/(n:ℝ)
  let a := 2*k*blockCost m t u (1/R)
  let E := outlierBound B m w r u
  have hh := irregular_probability n B w μ K hn hw h m r u (by unfold r n; positivity) hu
  have hm : q ≤ ∑ o, ν o := hp.trans_eq (path_fixation n B w μ K hn h).symm
  have hs : 0 < ∑ o, ν o := hq.trans_le hm
  have he : (∑ o, ν o) - ∑ o, ν o * f o ≤ (∑ o, ν o)*a + E := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    refine le_trans ?_ (add_le_add_right hh _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun o _ => ?_
    by_cases ho : K o 0 = n
    · obtain ⟨hg',hx,hf⟩ := hg o ho
      have he := mul_le_mul_of_nonneg_left (path_cost B m k hk t u R ht ht' hu.le hR
        (g o) hg' _ _ hx (K o) hf) (h.1 o)
      rw [mul_sub,mul_one,mul_add] at he
      simpa only [ν,fixedWeight,ite_eq_left ho] using he
    have hz := mul_nonneg (h.1 o) (bad_nonneg n B m r u (K o))
    simpa [ν,fixedWeight,ho] using hz
  have he₀ : 0 ≤ E := le_trans (Finset.sum_nonneg fun o _ =>
    mul_nonneg (h.1 o) (bad_nonneg n B m r u (K o))) hh
  have he₁ : E/(∑ o, ν o) ≤ E/q := div_le_div_of_nonneg_left he₀ hq hm
  have he₂ : residualGain B μ K g x y t v * v^B ≤ a + E/(∑ o, ν o) := by
    change (1 - (∑ o, ν o * f o)/((∑ o, ν o)*v^B)) * v^B ≤ _
    have hvB := pow_pos hv B
    rw [sub_mul,one_mul,show (∑ o, ν o * f o)/((∑ o, ν o)*v^B)*v^B = (∑ o, ν o * f o)/(∑ o, ν o) by field_simp]
    refine le_trans (sub_le_sub_right (pow_le_one₀ hv.le hv') _) ?_
    field_simp
    linarith only [he]
  refine le_trans (he₂.trans (add_le_add_right he₁ a)) ?_
  unfold a E r n blockCost remainder
  exact le_of_eq (by ring)

end SweepTracts
