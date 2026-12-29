module

public import ThreeBlob.Independence

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

open MeasureTheory

/-- `lem:quadratic` The leading coefficient is minus the product of the usage probabilities. -/
theorem covariance_expand {α : Type*} [Fintype α] (w X Y A B : α → ℝ)
    (t : ℝ) (h : ∀ x, A x * B x = 0) :
    covariance w (fun x => X x + t * A x) (fun x => Y x + t * B x) =
      -(mean w A * mean w B) * t ^ 2 + (covariance w X B + covariance w A Y) * t +
        covariance w X Y := by
  have he (x : α) :
      (X x + t * A x) * (Y x + t * B x) =
        X x * Y x + t * (X x * B x) + t * (A x * Y x) := by
    linear_combination t^2 * h x
  unfold covariance
  simp_rw [he]
  simp only [mean_add,mean_smul]
  ring

/-- `lem:quadratic` A quadratic with nonzero leading coefficient has finitely many zeros. -/
theorem finite_roots (a b c : ℝ) (ha : a ≠ 0) :
    {t : ℝ | a * t^2 + b * t + c = 0}.Finite := by
  by_cases hx : ∃ x : ℝ, a * x^2 + b * x + c = 0
  · obtain ⟨x,hx⟩ := hx
    apply (Set.Finite.insert x (Set.finite_singleton (-b/a-x))).subset
    intro y hy
    change a*y^2 + b*y + c = 0 at hy
    by_cases he : y = x
    · exact .inl he
    apply Or.inr
    have h : (y-x) * (a*(y+x)+b) = 0 := by linear_combination hy - hx
    have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he)
    change y = -b/a-x
    field_simp
    linarith
  apply Set.finite_empty.subset
  intro y hy
  exact (hx ⟨y,hy⟩).elim

variable [Fintype V] [Fintype E] {w : (V → Bool) → ℝ} {e : E}

omit [Fintype E] in
theorem positive_use (hp : ∀ s, 0 < w s) (ha : ∃ s, N.arm s i e) :
    0 < mean w (fun s => N.indicator i s e) := by
  obtain ⟨s,hs⟩ := ha
  refine sum_pos' (fun t _ => ?_) ⟨s,mem_univ _,?_⟩
  · exact mul_nonneg (hp _).le (by by_cases h : N.arm t i e <;> simp [indicator,h])
  simp [indicator,hs,hp s]

theorem continuous_cov (N : Network V E) (w : (V → Bool) → ℝ) (b : E → ℝ) (i j : Port) :
    Continuous (fun l : N.Free => N.cov w (N.metric b l) i j) := by
  have hc (d : Port) (s : V → Bool) := N.continuous_length b s d
  unfold cov covariance mean
  exact (continuous_finsetSum _ fun s _ => continuous_const.mul ((hc i s).mul (hc j s))).sub
    ((continuous_finsetSum _ fun s _ => continuous_const.mul (hc i s)).mul
      (continuous_finsetSum _ fun s _ => continuous_const.mul (hc j s)))

/-- `thm:cov` A changing tree arc generically forces a nonzero covariance. -/
theorem covariance_detects (hp : ∀ s, 0 < w s) (he : N.TreeArc e) (hm : N.Moves e i j)
    (b : E → ℝ) :
    ∀ᵐ l : N.Free, N.cov w (N.metric b l) i j ≠ 0 := by
  let A := fun s => N.indicator i s e
  let B := fun s => N.indicator j s e
  have hc : -(mean w A * mean w B) ≠ 0 :=
    neg_ne_zero.mpr (mul_pos (positive_use hp hm.2.1) (positive_use hp hm.2.2)).ne'
  apply section_null _ (N.continuous_cov w b i j) (Pi.single ⟨e,he⟩ 1)
  intro x
  let X := fun s => N.Length (N.metric b x) s i
  let Y := fun s => N.Length (N.metric b x) s j
  apply (finite_roots _ (covariance w X B + covariance w A Y) (covariance w X Y) hc).subset
  intro t ht
  have hd (s) : A s * B s = 0 := by
    by_cases h : N.arm s i e
    · simp [B,indicator,arm_disjoint hm.1 h]
    simp [A,indicator,h]
  change N.cov w _ i j = 0 at ht
  simp only [cov,N.move_length b he] at ht
  exact (covariance_expand w X Y A B t hd).symm.trans ht

/-- `thm:cov` For fixed interior inheritance generic lengths identify the center by covariance. -/
theorem covariance_identification (N : Network V E) (b : E → ℝ)
    {g : V → ℝ} (hg : ∀ x, 0 < g x ∧ g x < 1) :
    ∀ᵐ l : N.Free, (∀ i j, i ≠ j → N.cov (switchingWeight g) (N.metric b l) i j = 0) ↔
      N.Star := by
  by_cases hs : N.Star
  · exact Filter.Eventually.of_forall fun _ => iff_of_true
      (fun _ _ h => star_covariance hs h g _) hs
  obtain ⟨e,i,j,he,hm⟩ := move_of_not_star hs
  filter_upwards [covariance_detects (switching_positive hg) he hm b] with l hl
  exact iff_of_false (fun h => hl (h i j hm.1)) hs

end Network

end ThreeBlob
