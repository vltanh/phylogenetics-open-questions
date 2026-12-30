module

public import ThinBinets.Exposure
public import ThinBinets.Variance

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X]

def twiceAt (a b o : Fin 3) (w : ℝ) : ℝ :=
  if (a+o).val < (b+o).val then 2*w else if a = b then w else 0

theorem table3 (a b : Fin 3) (w : ℝ) :
    2 * twiceAt a b 0 w + twiceAt a b 1 w + twiceAt a b 2 w =
    4*w + 2*(cycleWeight a b*w) := by
  fin_cases a <;> fin_cases b <;> norm_num [twiceAt,cycleWeight, Fin.val_add] <;> ring

theorem twice_sweep {D : X → X → ℝ} (h : SimpleDigraph D) (σ : X → Fin 3) (o : Fin 3)
    {f g : X → ℕ} (hf : Injective f) (op : ∀ x y, g x < g y ↔ f y < f x) :
    sweep D σ f g o = ∑ x, ∑ y, twiceAt (σ x) (σ y) o (D x y) := by
  unfold sweep forward
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [key_compare,op]
  by_cases e : σ x = σ y
  · rcases lt_trichotomy (f x) (f y) with a|a|a
    · simp [twiceAt,e,a,not_lt_of_ge a.le]
    · obtain rfl := hf a
      simp [twiceAt,h.1]
    simp [twiceAt,e,a,not_lt_of_ge a.le]
  have ne : (σ x+o).val ≠ (σ y+o).val :=
    fun eq => e (add_right_cancel (Fin.ext eq))
  simp only [ne,twiceAt,e,false_and,or_false,ite_false]
  split <;> ring

/-- `lem:sweep` Cyclic rotations of the sign classes and opposite within-class orders capture a quarter of the exposed imbalance. -/
theorem sweep_gain {D : X → X → ℝ} (h : SimpleDigraph D) (a : X → Bool)
    {f g : X → ℕ} (hf : Injective f) (op : ∀ x y, g x < g y ↔ f y < f x) :
    2 * sweep D (tier D a) f g 0 + sweep D (tier D a) f g 1 + sweep D (tier D a) f g 2 =
    4 * totalWeight D + 2 * benefit D a := by
  simp only [twice_sweep h _ _ hf op,← flux_sum,totalWeight,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => table3 _ _ _)

/-- `thm:ordered` A deterministic cut and rotation give a linear order with surplus proportional to the single directions. -/
theorem order_gain {D : X → X → ℝ} (h : SimpleDigraph D) {r : ℝ}
    (p : 0 < r) (n : FieldSize X ≤ r^2) :
    ∃ a : X → Bool, Exposure (benefit D) univ a ∧
      ∃ f : X → ℕ, Injective f ∧ Rotated D a f ∧
      16 * r * totalWeight D + singles D ≤ 32 * r * forward D f := by
  obtain ⟨a,ex,hb⟩ := expose_bits (benefit D)
  have e : singles D ≤ 8*r*benefit D a := by
    apply le_of_mul_le_mul_right _ (field_pos (X → Bool))
    linarith [large_cut h p n,mul_le_mul_of_nonneg_left hb p.le]
  refine ⟨a,ex,?_⟩
  let f (x : X) := (Fintype.equivFin X x).val
  let g (x : X) := Fintype.card X - f x
  have hf : Injective f := Fin.val_injective.comp (Fintype.equivFin X).injective
  have op (x y) : g x < g y ↔ f y < f x := by
    have hx : f x < Fintype.card X := (Fintype.equivFin X x).isLt
    have hy : f y < Fintype.card X := (Fintype.equivFin X y).isLt
    unfold g
    omega
  have hg : Injective g := by
    intro x y he
    apply hf
    by_contra hn
    rcases lt_or_gt_of_ne hn with l|l
    · exact ((op y x).mpr l).ne he.symm
    exact ((op x y).mpr l).ne he
  by_contra! no
  have b (o : Fin 3) : 32*r*sweep D (tier D a) f g o < 2*(16*r*totalWeight D+singles D) := by
    unfold sweep
    linarith [no _ (key_inj (tier D a) o hf) ⟨o,Or.inl rfl⟩,
      no _ (key_inj (tier D a) o hg) ⟨o,Or.inr rfl⟩]
  linarith [b 0,b 1,b 2,congrArg ((r:ℝ) * ·) (sweep_gain h a hf op)]

end
end ThinBinets
