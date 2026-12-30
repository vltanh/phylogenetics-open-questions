module

public import ThinBinets.Sweep

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem series_one (f : X → ℕ) (n : ℕ) {x y : X} (hx : f x < n) (hy : f y < n) :
    (series f n).call x y = 1 ↔ f x < f y := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [series,Plan.call,decide_eq_true_eq]
    by_cases a : f x < n
    · by_cases b : f y < n
      · simp [a,b,ih a b]
      simp [a,b,show f x < f y by omega]
    by_cases b : f y < n <;> simp [a,b,show ¬f x < f y by omega]

/-- `lem:linear` A series expression realizes a prescribed total order. -/
theorem realize_order (T D : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℕ) :
    forward D f ≤ objective T D (series (Rank f) (Fintype.card X)) := by
  unfold objective directedScore
  simp only [series_one _ _ (rank_lt f _) (rank_lt f _),rank_iff]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => sum_nonneg fun y _ => by
    split <;> first | exact hT x y | exact le_rfl)

/-- `lem:upper` A split plan can collect at most one direction per pair even with both directions requested. -/
theorem upper_opt {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (t : Plan X) :
    4 * objective T D t ≤ 4 * totalWeight T + 2 * totalWeight D + singles D := by
  let A (x y) := if t.call x y = 1 then D x y else 0
  obtain ⟨f,g,hf,hg,eq⟩ := orders t
  have pair (x y) : 2*(A x y + A y x) ≤ D x y + D y x + (D x y - D y x)^2 := by
    have ne (a : t.call x y = 1) (b : t.call y x = 1) : False := by
      simp only [eq,comparePair] at a b
      split_ifs at a b <;> first | contradiction | omega
    unfold A
    split_ifs <;> try exact (ne (by assumption) (by assumption)).elim
    all_goals rcases h.2 x y with p|p <;> rcases h.2 y x with q|q <;> norm_num [p,q]
  have p := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => pair x y
  simp only [sum_add_distrib, ← mul_sum] at p
  rw [sum_comm (f:=fun x y => A y x),sum_comm (f:=fun x y => D y x)] at p
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    show (if t.call x y = 0 then T x y else 0) ≤ T x y from by
      split <;> first | exact le_rfl | exact hT x y
  unfold objective directedScore totalWeight singles
  unfold A at p
  linarith

/-- `thm:sparse` Comparing the order with the all-tree plan improves the approximation ratio for every finite taxon count. -/
theorem sparse_ratio {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) {r : ℝ} (p : 1 ≤ r) (n : FieldSize X ≤ r^2) :
    ∃ f : X → ℕ, Injective f ∧ (∃ a, Exposure (benefit D) univ a ∧ Rotated D a f) ∧
      ∀ t : Plan X, (8*r+1) * objective T D t ≤ (24*r+1) *
        max (objective T D .tips) (objective T D (series (Rank f) (Fintype.card X))) := by
  obtain ⟨a,ex,f,inj,rot,z⟩ := order_gain h (by linarith : 0 < r) n
  refine ⟨f,inj,⟨a,ex,rot⟩,?_⟩
  intro t
  let M := max (objective T D .tips) (objective T D (series (Rank f) (Fintype.card X)))
  have A : totalWeight T ≤ M := by
    have : objective T D .tips = totalWeight T := by
      simp [totalWeight,objective,directedScore,Plan.call]
    rw [← this]
    exact le_max_left _ _
  have B : forward D f ≤ M := (realize_order T D hT f).trans (le_max_right _ _)
  have q : 0 ≤ 2 * totalWeight D - singles D := by
    have row (x y) : (D x y - D y x)^2 ≤ D x y + D y x := by
      rcases h.2 x y with l|l <;> rcases h.2 y x with u|u <;> norm_num [l,u]
    have e := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => row x y
    simp only [sum_add_distrib] at e
    rw [sum_comm (f:=fun x y => D y x)] at e
    unfold totalWeight singles
    linarith
  have nonneg : 0 ≤ 8*r-1 := by linarith
  have U := upper_opt h T hT t
  change _ ≤ (24*r+1) * M
  linarith [mul_nonneg nonneg q, mul_le_mul_of_nonneg_left U (show 0 ≤ 8*r+1 by linarith),
    mul_le_mul_of_nonneg_left A (show 0 ≤ 8*r+1 by linarith),
    mul_le_mul_of_nonneg_left B (show 0 ≤ r by linarith)]

/-- `thm:input` The same construction covers a third of the input and gains a finite surplus without opposite directions. -/
theorem input_bound {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) {r : ℝ} (p : 1 ≤ r) (n : FieldSize X ≤ r^2) :
    ∃ f : X → ℕ, Injective f ∧ (∃ a, Exposure (benefit D) univ a ∧ Rotated D a f) ∧
      ∃ t ∈ ({Plan.tips,series (Rank f) (Fintype.card X)} : Finset (Plan X)),
        totalWeight T + totalWeight D ≤ 3 * objective T D t ∧
        ((∀ x y, D x y = 0 ∨ D y x = 0) →
          (8*r+1) * (totalWeight T + totalWeight D) ≤ (24*r+1) * objective T D t) := by
  obtain ⟨a,ex,f,inj,rot,z⟩ := order_gain h (by linarith : 0 < r) n
  refine ⟨f,inj,⟨a,ex,rot⟩,?_⟩
  obtain ⟨t,mem,best⟩ := ({Plan.tips,series (Rank f) (Fintype.card X)} : Finset (Plan X)).exists_max_image
    (objective T D) ⟨Plan.tips,by simp⟩
  have A : totalWeight T ≤ objective T D t := by
    have : objective T D .tips = totalWeight T := by
      simp [totalWeight,objective,directedScore,Plan.call]
    rw [← this]
    exact best _ (by simp)
  have B : forward D f ≤ objective T D t := (realize_order T D hT f).trans (best _ (by simp))
  have q : 0 ≤ singles D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have gain := z.trans (mul_le_mul_of_nonneg_left B (by linarith))
  refine ⟨t,mem,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < 16*r)
    linarith [mul_le_mul_of_nonneg_left A (by linarith : 0 ≤ 16*r)]
  intro single
  have row (x y) : (D x y - D y x)^2 = D x y + D y x := by
    rcases h.2 x y with l|l <;> rcases h.2 y x with u|u <;> rcases single x y with e|e <;>
      simp [l,u]
    all_goals linarith
  have e : singles D = 2 * totalWeight D := by
    simp only [singles,row,sum_add_distrib]
    rw [sum_comm (f:=fun x y => D y x)]
    unfold totalWeight
    ring
  linarith [mul_le_mul_of_nonneg_left A (by linarith : 0 ≤ 8*r+1)]

end
end ThinBinets
