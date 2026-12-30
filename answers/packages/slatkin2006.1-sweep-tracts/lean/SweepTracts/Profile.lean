module

public import SweepTracts.Trace

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
private theorem mass_pair (P : A → A → ℝ) (h : rowLaw P) (a b : A) :
    ∑ u, ∑ v, P a u * P b v = 1 := by
  simp_rw [← Finset.mul_sum, h.2, mul_one, h.2]

theorem pair_bounds (s : List (A → A → ℝ))
    (h : ∀ P ∈ s, rowLaw P) (a b : A) : 0 ≤ stayApart s a b ∧ stayApart s a b ≤ 1 := by
  induction s generalizing a b with
  | nil => simp only [stayApart]; split <;> norm_num
  | cons P tail ih =>
    have hp := h P List.mem_cons_self
    have ht : ∀ P ∈ tail, rowLaw P := fun P hP => h P (List.mem_cons_of_mem _ hP)
    rw [stayApart]
    split
    · norm_num
    · refine ⟨Finset.sum_nonneg (fun u _ => Finset.sum_nonneg fun v _ => ?_),
        le_trans ?_ (mass_pair P hp a b).le⟩
      · exact mul_nonneg (mul_nonneg (hp.1 a u) (hp.1 b v)) (ih ht u v).1
      · exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          mul_le_of_le_one_right (mul_nonneg (hp.1 a u) (hp.1 b v)) (ih ht u v).2

omit [DecidableEq A] in
private theorem card_pos (A : Type*) [Fintype A] [Nonempty A] :
    (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos

private theorem marker_stochastic [Nonempty A] (x : I → A) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (s : A → I) : rowLaw (markerRow t x s) := by
  have hc := card_pos A
  constructor
  · intro a b
    unfold markerRow
    exact add_nonneg (by split <;> first | exact ht | exact le_rfl)
      (div_nonneg (sub_nonneg.mpr ht') hc.le)
  · intro a
    simp [markerRow, Finset.sum_add_distrib]
    field_simp
    ring

/-- `prop:marker` Survival along ordinary generations. -/
theorem neutral_survival [Nonempty A] (n : ℕ) (a b : A) :
    stayApart (List.replicate n (neutralRow A)) a b =
      if a = b then 0 else nonmerge A ^ n := by
  induction n generalizing a b with
  | zero => simp [stayApart]
  | succ n ih =>
    rw [List.replicate_succ, stayApart]
    split
    · rfl
    · have hc := card_pos A
      have hs (a : A) : ∑ b : A, (if a = b then (0:ℝ) else nonmerge A ^ n) =
          (Fintype.card A : ℝ) * nonmerge A ^ n - nonmerge A ^ n := by
        have eq (b : A) : (if a = b then (0:ℝ) else nonmerge A ^ n) =
            nonmerge A ^ n - (if a = b then nonmerge A ^ n else 0) := by
          split <;> simp
        simp [eq, Finset.sum_sub_distrib]
      simp_rw [ih, neutralRow, ← Finset.mul_sum, hs]
      rw [pow_succ]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      conv_rhs => rhs; unfold nonmerge
      field_simp

private theorem loss_identity (P : A → A → ℝ) (hp : rowLaw P)
    (a b : A) (tail : List (A → A → ℝ)) (hab : a ≠ b) :
    1 - stayApart (P::tail) a b =
      ∑ u, ∑ v, P a u * P b v * (1 - stayApart tail u v) := by
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mass_pair P hp]
  rw [stayApart, ite_eq_right hab]

/-- `prop:marker` Probability bound when both focal paths reach the same ancestor. -/
theorem preserved_pair [Nonempty A] (t : ℝ) (x : I → A) (s : List (A → I))
    (a b : A) (ht : 0 ≤ t) (ht' : t ≤ 1) (h : ancestor x s a = ancestor x s b) :
    stayApart (s.map (markerRow t x)) a b ≤ 1 - t^(2*s.length) := by
  induction s generalizing a b with
  | nil => simp [ancestor] at h; simp [h, stayApart]
  | cons step tail ih =>
    simp only [List.map_cons, List.length_cons]
    by_cases e : a = b
    · rw [stayApart, ite_eq_left e]
      exact sub_nonneg.mpr (pow_le_one₀ ht ht')
    let P := markerRow t x step
    let rest := tail.map (markerRow t x)
    have hp := marker_stochastic x t ht ht' step
    have hr (R) (hR : R ∈ rest) : rowLaw R := by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hR
      exact marker_stochastic x t ht ht' s
    have hl (u v) := sub_nonneg.mpr (pair_bounds rest hr u v).2
    have hk : ∀ a, t ≤ P a (x (step a)) := by
      intro a
      simp only [P, markerRow, ↓reduceIte]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ht') (card_pos A).le)
    let u := x (step a)
    let v := x (step b)
    have hd := ih u v h
    apply le_sub_comm.mp
    rw [loss_identity P hp _ _ rest e]
    rw [Nat.mul_succ, pow_add, mul_comm (t^_), sq]
    have base : t * t * t^(2*tail.length) ≤ P a u * P b v * (1 - stayApart rest u v) :=
      mul_le_mul (mul_le_mul (hk _) (hk _) ht (hp.1 _ _)) (le_sub_comm.mp hd)
        (pow_nonneg ht _) (mul_nonneg (hp.1 _ _) (hp.1 _ _))
    refine le_trans (le_trans base (Finset.single_le_sum (f := fun j =>
      P a u * P b j * (1 - stayApart rest u j)) (fun j _ =>
      mul_nonneg (mul_nonneg (hp.1 _ _) (hp.1 _ _)) (hl u j)) (Finset.mem_univ v))) ?_
    exact Finset.single_le_sum (f := fun i =>
      ∑ j, P a i * P b j * (1 - stayApart rest i j)) (fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp.1 _ _) (hp.1 _ _)) (hl i j))
      (Finset.mem_univ u)

/-- `prop:marker` Marker gain for fixed entrances and fixed focal map. -/
theorem hard_sweep_profile [Nonempty A] (t : ℝ) (x : I → A) (s : List (A → I))
    (a b f : A) (ht : 0 ≤ t) (ht' : t ≤ 1) (h : carriers x s Set.univ f)
    (v : ℝ) (J : ℕ) (hv : 0 < v) :
    1 - (1 - t^(2*s.length)) / v^s.length ≤
      normalizedGain (speciesMatch v J (v^s.length))
        (speciesMatch v J (stayApart (s.map (markerRow t x)) a b)) := by
  have h₁ := founder x s Set.univ f h
  have h₂ := preserved_pair t x s a b ht ht' ((h₁ a trivial).trans (h₁ b trivial).symm)
  unfold normalizedGain speciesMatch
  have hx : 0 < 1 - (1 - (2/3) * v^J * v^s.length) := by
    rw [sub_sub_cancel]
    positivity
  rw [le_div_iff₀ hx, sub_sub_cancel]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₂ (pow_pos hv J).le]

end SweepTracts
