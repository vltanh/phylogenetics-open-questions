import ThreeTaxa

noncomputable section
namespace WaldCorner
open Set Finset
variable {A : Type*}
def Hierarchical (P : A → A → ℝ) := ∀ i j k, min (P i k) (P k j) ≤ P i j

private theorem fork_le {P : A→A→ℝ} (symm : ∀i j, P i j=P j i) (h : Hierarchical P)
    {i j k : A} (strict : P i j<P i k) : P j k ≤ P i j := by
  have u := h i j k
  rw [symm k j] at u
  exact (min_le_iff.mp u).resolve_left (not_le.mpr strict)

private theorem four_ordered {P : A→A→ℝ} (symm : ∀i j, P i j=P j i) (h : Hierarchical P)
    (nn : ∀i j,0≤P i j) (i j k l : A) (ab : P i j≤P k l) :
    min (P i k*P j l) (P i l*P j k)≤P i j*P k l := by
  by_cases p : P i k≤P i j
  · by_cases q : P j l≤P k l
    · exact min_le_iff.mpr (Or.inl (mul_le_mul p q (nn _ _) (nn _ _)))
    · have r : P i l≤P i j := by
        have f := fork_le symm h (i:=j) (j:=i) (k:=l) (by rw [symm j i]; linarith)
        simpa only [symm j i] using f
      have s : P j k≤P k l := by
        have f := fork_le symm h (i:=l) (j:=k) (k:=j) (by rw [symm l k,symm l j]; exact lt_of_not_ge q)
        rw [symm k j,symm l k] at f
        exact f
      exact min_le_iff.mpr (Or.inr (mul_le_mul r s (nn _ _) (nn _ _)))
  · have r := fork_le symm h (lt_of_not_ge p)
    by_cases q : P i l≤P k l
    · exact min_le_iff.mpr (Or.inr (by rw [mul_comm (P i l)]; exact mul_le_mul r q (nn _ _) (nn _ _)))
    · have s : P i k≤P k l := by
        have f := fork_le symm h (i:=l) (j:=k) (k:=i) (by rw [symm l k,symm l i]; exact lt_of_not_ge q)
        rw [symm k i,symm l k] at f
        exact f
      have v := fork_le symm h (i:=i) (j:=j) (k:=l) (lt_of_le_of_lt ab (lt_of_not_ge q))
      exact min_le_iff.mpr (Or.inl (by rw [mul_comm (P i k)]; exact mul_le_mul v s (nn _ _) (nn _ _)))

theorem hierarchical_fourPoint {P : A→A→ℝ} (symm : ∀i j, P i j=P j i)
    (h : Hierarchical P) (nn : ∀i j,0≤P i j) (i j k l : A) :
    min (P i k*P j l) (P i l*P j k)≤P i j*P k l := by
  rcases le_total (P i j) (P k l) with s|s
  · exact four_ordered symm h nn i j k l s
  · have w := four_ordered symm h nn k l i j s
    rwa [symm k i,symm l j,symm k j,symm l i,mul_comm (P j k),mul_comm (P k l)] at w

def towardsStar [DecidableEq A] (P : A→A→ℝ) (c u : ℝ) (i j : A) : ℝ :=
  if i=j then 1 else (1-u)*P i j+u*c

theorem hierarchical_star_segment [DecidableEq A] {P : A→A→ℝ} (h : Hierarchical P)
    (box : ∀i j, P i j∈Set.Icc 0 1) {c u : ℝ}
    (hc : c∈Set.Icc 0 1) (hu : u∈Set.Icc 0 1) : Hierarchical (towardsStar P c u) := by
  let f (z : ℝ) := (1-u)*z+u*c
  have m : Monotone f := fun _ _ le => add_le_add_right (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hu.2)) _
  have b (i j : A) : f (P i j)≤1 := by
    change (1-u)*P i j+u*c ≤ 1
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (box i j).2),
      mul_nonneg hu.1 (sub_nonneg.mpr hc.2)]
  intro i j k
  by_cases e : i=j
  · subst j
    simp only [towardsStar,if_pos rfl]
    by_cases q : i=k
    · subst k; simp
    · simp only [if_neg q,if_neg (Ne.symm q)]
      exact (min_le_left _ _).trans (b i k)
  · by_cases ik : i=k
    · subst k; simp [towardsStar,e]
    · by_cases kj : k=j
      · subst k; simp [towardsStar,e]
      · simp only [towardsStar,if_neg e,if_neg ik,if_neg kj]
        exact m.map_min.symm.trans_le (m (h i j k))

/-- A nonnegative vector on a finite sphere can be joined to its common
equicorrelation point with squared-length factor 1-1/d. -/
theorem finite_centre_gap {I : Type*} [Fintype I] [Nonempty I] (x : I→ℝ)
    (nn : ∀i,0≤x i) {r : ℝ} (r0 : 0≤r) (sphere : ∑i,x i^2=r^2) :
    ∑i,(x i-r/Fintype.card I)^2 ≤ (1-1/(Fintype.card I:ℝ))*r^2 := by
  have d : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have sums : r≤∑i,x i := by
    have w := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=x) (fun i _ => nn i)
    rw [sphere] at w
    exact le_of_sq_le_sq w (Finset.sum_nonneg (fun i _ => nn i))
  have eq : ∑i,(x i-r/(Fintype.card I:ℝ))^2 =
      r^2 - 2*(r/(Fintype.card I:ℝ))*(∑i,x i)+(Fintype.card I:ℝ)*(r/(Fintype.card I:ℝ))^2 := by
    simp_rw [show ∀ i, (x i-r/(Fintype.card I:ℝ))^2 =
      x i^2-2*(r/(Fintype.card I:ℝ))*x i+(r/(Fintype.card I:ℝ))^2 by intro i; ring,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sphere,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [eq]
  have bound := mul_nonneg (div_nonneg r0 d.le) (sub_nonneg.mpr sums)
  calc _ ≤ r^2-2*(r/(Fintype.card I:ℝ))*r+(Fintype.card I:ℝ)*(r/(Fintype.card I:ℝ))^2 := by linarith
       _ = _ := by field_simp [ne_of_gt d]; ring

/-- Four pendant transmissions proportional to 1,2,3,4 give pair
correlations proportional to 2,3,4,6,8,12. Their three pair products agree.
After a strict positive affine shift, all three are distinct. -/
theorem four_star_chord_obstruction {a c u : ℝ} (ha : 0<a) (hc : 0<c)
    (hu : u∈Set.Ioo (0:ℝ) 1) :
    let f := fun z : ℝ => (1-u)*(a*z)+u*c
    f 4*f 6 < min (f 2*f 12) (f 3*f 8) := by
  dsimp
  have pos := mul_pos (mul_pos (sub_pos.mpr hu.2) ha) (mul_pos hu.1 hc)
  apply lt_min <;> nlinarith

end WaldCorner
