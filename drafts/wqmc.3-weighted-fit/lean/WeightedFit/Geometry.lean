module
public import WeightedFit.Basic

@[expose] public section
namespace WeightedFit

/-- A literal seven-leaf caterpillar: leaves a,b,c,d,e,f,g are 0..6 and
    successive spine edges x,y,z,w are 7..10. -/
abbrev Seven := Fin 11 → ℝ

def PositiveSeven (l : Seven) : Prop := ∀ i, 0 < l i

/-- Sorted quartet supports are the 35 four-subsets in lexicographic order.
    Internal length is the spine interval between the two middle attachment positions. -/
def catSevenI (l : Seven) : Fin 35 → ℝ :=
  ![l 7,
    l 7,
    l 7,
    l 7,
    l 7 + l 8,
    l 7 + l 8,
    l 7 + l 8,
    l 7 + l 8 + l 9,
    l 7 + l 8 + l 9,
    l 7 + l 8 + l 9 + l 10,
    l 8,
    l 8,
    l 8,
    l 8 + l 9,
    l 8 + l 9,
    l 8 + l 9 + l 10,
    l 9,
    l 9,
    l 9 + l 10,
    l 10,
    l 8,
    l 8,
    l 8,
    l 8 + l 9,
    l 8 + l 9,
    l 8 + l 9 + l 10,
    l 9,
    l 9,
    l 9 + l 10,
    l 10,
    l 9,
    l 9,
    l 9 + l 10,
    l 10,
    l 10]

/-- Pendant sum is the four pendant edges plus the two outside spine intervals. -/
def catSevenP (l : Seven) : Fin 35 → ℝ :=
  ![l 0 + l 1 + l 2 + l 3 + l 8,
    l 0 + l 1 + l 2 + l 4 + l 8 + l 9,
    l 0 + l 1 + l 2 + l 5 + l 8 + l 9 + l 10,
    l 0 + l 1 + l 2 + l 6 + l 8 + l 9 + l 10,
    l 0 + l 1 + l 3 + l 4 + l 9,
    l 0 + l 1 + l 3 + l 5 + l 9 + l 10,
    l 0 + l 1 + l 3 + l 6 + l 9 + l 10,
    l 0 + l 1 + l 4 + l 5 + l 10,
    l 0 + l 1 + l 4 + l 6 + l 10,
    l 0 + l 1 + l 5 + l 6,
    l 0 + l 2 + l 3 + l 4 + l 7 + l 9,
    l 0 + l 2 + l 3 + l 5 + l 7 + l 9 + l 10,
    l 0 + l 2 + l 3 + l 6 + l 7 + l 9 + l 10,
    l 0 + l 2 + l 4 + l 5 + l 7 + l 10,
    l 0 + l 2 + l 4 + l 6 + l 7 + l 10,
    l 0 + l 2 + l 5 + l 6 + l 7,
    l 0 + l 3 + l 4 + l 5 + l 7 + l 8 + l 10,
    l 0 + l 3 + l 4 + l 6 + l 7 + l 8 + l 10,
    l 0 + l 3 + l 5 + l 6 + l 7 + l 8,
    l 0 + l 4 + l 5 + l 6 + l 7 + l 8 + l 9,
    l 1 + l 2 + l 3 + l 4 + l 7 + l 9,
    l 1 + l 2 + l 3 + l 5 + l 7 + l 9 + l 10,
    l 1 + l 2 + l 3 + l 6 + l 7 + l 9 + l 10,
    l 1 + l 2 + l 4 + l 5 + l 7 + l 10,
    l 1 + l 2 + l 4 + l 6 + l 7 + l 10,
    l 1 + l 2 + l 5 + l 6 + l 7,
    l 1 + l 3 + l 4 + l 5 + l 7 + l 8 + l 10,
    l 1 + l 3 + l 4 + l 6 + l 7 + l 8 + l 10,
    l 1 + l 3 + l 5 + l 6 + l 7 + l 8,
    l 1 + l 4 + l 5 + l 6 + l 7 + l 8 + l 9,
    l 2 + l 3 + l 4 + l 5 + l 8 + l 10,
    l 2 + l 3 + l 4 + l 6 + l 8 + l 10,
    l 2 + l 3 + l 5 + l 6 + l 8,
    l 2 + l 4 + l 5 + l 6 + l 8 + l 9,
    l 3 + l 4 + l 5 + l 6 + l 9]

def catSevenSame (l m : Seven) : Prop :=
  ∀ q, catSevenI l q * catSevenP m q = catSevenI m q * catSevenP l q

def deleteD (l : Seven) : Six :=
  ![l 0, l 1, l 2, l 4, l 5, l 6, l 7, l 8 + l 9, l 10]
def deleteA (l : Seven) : Six :=
  ![l 1 + l 7, l 2, l 3, l 4, l 5, l 6, l 8, l 9, l 10]
def deleteG (l : Seven) : Six :=
  ![l 0, l 1, l 2, l 3, l 4, l 5 + l 10, l 7, l 8, l 9]

def deleteDIndex : Fin 15 → Fin 35 :=
  ![1, 2, 3, 7, 8, 9, 13, 14, 15, 19, 23, 24, 25, 29, 33]

theorem deleteD_I (l : Seven) (q : Fin 15) :
    catI (deleteD l) q = catSevenI l (deleteDIndex q) := by
  fin_cases q <;> simp [catI, deleteD, catSevenI, deleteDIndex] <;> ring

theorem deleteD_P (l : Seven) (q : Fin 15) :
    catP (deleteD l) q = catSevenP l (deleteDIndex q) := by
  fin_cases q <;> simp [catP, deleteD, catSevenP, deleteDIndex] <;> ring

theorem deleteD_same {l m : Seven} (h : catSevenSame l m) :
    catSame (deleteD l) (deleteD m) := by
  intro q
  rw [deleteD_I, deleteD_P, deleteD_I, deleteD_P]
  exact h (deleteDIndex q)

theorem deleteD_positive {l : Seven} (h : PositiveSeven l) :
    Positive (deleteD l) := by
  intro i
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10
  fin_cases i <;> simp [deleteD] <;> positivity

def deleteAIndex : Fin 15 → Fin 35 :=
  ![20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]

theorem deleteA_I (l : Seven) (q : Fin 15) :
    catI (deleteA l) q = catSevenI l (deleteAIndex q) := by
  fin_cases q <;> simp [catI, deleteA, catSevenI, deleteAIndex] <;> ring

theorem deleteA_P (l : Seven) (q : Fin 15) :
    catP (deleteA l) q = catSevenP l (deleteAIndex q) := by
  fin_cases q <;> simp [catP, deleteA, catSevenP, deleteAIndex] <;> ring

theorem deleteA_same {l m : Seven} (h : catSevenSame l m) :
    catSame (deleteA l) (deleteA m) := by
  intro q
  rw [deleteA_I, deleteA_P, deleteA_I, deleteA_P]
  exact h (deleteAIndex q)

theorem deleteA_positive {l : Seven} (h : PositiveSeven l) :
    Positive (deleteA l) := by
  intro i
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10
  fin_cases i <;> simp [deleteA] <;> positivity

def deleteGIndex : Fin 15 → Fin 35 :=
  ![0, 1, 2, 4, 5, 7, 10, 11, 13, 16, 20, 21, 23, 26, 30]

theorem deleteG_I (l : Seven) (q : Fin 15) :
    catI (deleteG l) q = catSevenI l (deleteGIndex q) := by
  fin_cases q <;> simp [catI, deleteG, catSevenI, deleteGIndex] <;> ring

theorem deleteG_P (l : Seven) (q : Fin 15) :
    catP (deleteG l) q = catSevenP l (deleteGIndex q) := by
  fin_cases q <;> simp [catP, deleteG, catSevenP, deleteGIndex] <;> ring

theorem deleteG_same {l m : Seven} (h : catSevenSame l m) :
    catSame (deleteG l) (deleteG m) := by
  intro q
  rw [deleteG_I, deleteG_P, deleteG_I, deleteG_P]
  exact h (deleteGIndex q)

theorem deleteG_positive {l : Seven} (h : PositiveSeven l) :
    Positive (deleteG l) := by
  intro i
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10
  fin_cases i <;> simp [deleteG] <;> positivity

/-- The three concrete cases used by the six-leaf algebra.
    This is an explicit test on edge coordinates, not a graph-cover assumption. -/
def CatChartCondition (l : Six) : Prop :=
  l 0 ≠ l 1 ∨ l 4 ≠ l 5 ∨
    (l 0 = l 1 ∧ l 4 = l 5 ∧ l 2 = l 0 + l 6 ∧ l 3 = l 4 + l 8)

/-- Every seven-caterpillar has one of three explicitly given six-leaf charts. -/
theorem seven_chart_choice (l : Seven) :
    CatChartCondition (deleteD l) ∨ CatChartCondition (deleteA l) ∨
      CatChartCondition (deleteG l) := by
  by_cases hab : l 0 = l 1
  · by_cases hfg : l 5 = l 6
    · by_cases hc : l 2 = l 0 + l 7
      · by_cases he : l 4 = l 5 + l 10
        · left
          unfold CatChartCondition
          right
          right
          have h : l 0 = l 1 ∧ l 5 = l 6 ∧ l 2 = l 0 + l 7 ∧
              l 4 = l 5 + l 10 := ⟨hab, hfg, hc, he⟩
          simpa [deleteD] using h
        · right; right
          exact Or.inr (Or.inl (by simpa [deleteG] using he))
      · right; left
        apply Or.inl
        change l 1 + l 7 ≠ l 2
        rw [← hab]
        exact Ne.symm hc
    · left
      exact Or.inr (Or.inl (by simpa [deleteD] using hfg))
  · left
    exact Or.inl (by simpa [deleteD] using hab)

/-- The local normalized quartet weight, on positive internal and pendant lengths. -/
noncomputable def localQuartetWeight (i p : ℝ) : ℝ := 2*i/(p+2*i)

theorem localWeight_between {i p : ℝ} (hi : 0 < i) (hp : 0 < p) :
    0 < localQuartetWeight i p ∧ localQuartetWeight i p < 1 := by
  constructor
  · unfold localQuartetWeight; positivity
  · unfold localQuartetWeight
    apply (div_lt_one (by positivity : 0 < p+2*i)).2
    linarith

/-- A normalized weight equation in undivided form. -/
theorem weight_equation {i p w : ℝ} (hden : p+2*i ≠ 0)
    (h : localQuartetWeight i p = w) : (2-2*w)*i-w*p = 0 := by
  have he : 2*i = w*(p+2*i) := (div_eq_iff hden).mp h
  nlinarith

/-- Inserting a leaf into a fixed edge splits its length into a+b.
    The two quartet pendant sums are K₁+t+b and K₂+t+a. -/
theorem internal_attachment_difference
    (a b t a' b' t' K₁ K₂ w₁ w₂ : ℝ)
    (hsum : a+b=a'+b')
    (h₁ : (2-2*w₁)*a-w₁*(K₁+t+b)=0)
    (h₁' : (2-2*w₁)*a'-w₁*(K₁+t'+b')=0)
    (h₂ : (2-2*w₂)*b-w₂*(K₂+t+a)=0)
    (h₂' : (2-2*w₂)*b'-w₂*(K₂+t'+a')=0) :
    (2-w₁)*(a'-a)-w₁*(t'-t)=0 ∧
    (2-w₂)*(b'-b)-w₂*(t'-t)=0 := by
  constructor
  · linear_combination h₁' - h₁ - w₁*hsum
  · linear_combination h₂' - h₂ - w₂*hsum

/-- Two internal-edge attachment observations uniquely recover both split lengths
    and the new pendant length once the base edge length is fixed. -/
theorem internal_attachment_unique
    (da db dt w₁ w₂ : ℝ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hu₁ : w₁ < 1) (hu₂ : w₂ < 1)
    (hsum : da+db=0)
    (h₁ : (2-w₁)*da-w₁*dt=0)
    (h₂ : (2-w₂)*db-w₂*dt=0) : da=0 ∧ db=0 ∧ dt=0 := by
  have hp₁ : 0 < 2-w₁ := by linarith
  have hp₂ : 0 < 2-w₂ := by linarith
  have hc : 0 < (2-w₂)*w₁+(2-w₁)*w₂ :=
    add_pos (mul_pos hp₂ hw₁) (mul_pos hp₁ hw₂)
  have hz : ((2-w₂)*w₁+(2-w₁)*w₂)*dt=0 := by
    linear_combination -(2-w₂)*h₁ -(2-w₁)*h₂ + (2-w₁)*(2-w₂)*hsum
  have hdt : dt=0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hc)
  have hda : da=0 := by
    rw [hdt] at h₁
    have hz' : (2-w₁)*da=0 := by nlinarith [h₁]
    exact (mul_eq_zero.mp hz').resolve_left (ne_of_gt hp₁)
  exact ⟨hda, by linarith [hsum], hdt⟩

/-- On a pendant edge, a quartet replacing the old leaf identifies b+t.
    A quartet containing both old and new leaves has internal length b. -/
theorem pendant_attachment_difference
    (a b t a' b' t' K w : ℝ)
    (hsum : a+b=a'+b')
    (h₁ : (2-2*w)*b-w*(K+a+t)=0)
    (h₁' : (2-2*w)*b'-w*(K+a'+t')=0) :
    (2-w)*(b'-b)-w*(t'-t)=0 := by
  linear_combination h₁' - h₁ - w*hsum

theorem pendant_attachment_unique (db dt w : ℝ)
    (hsum : db+dt=0) (h : (2-w)*db-w*dt=0) : db=0 ∧ dt=0 := by
  have he : 2*db=0 := by linear_combination h + w*hsum
  constructor <;> linarith

end WeightedFit
