module
public import WeightedFit.Unequal
@[expose] public section
namespace WeightedFit

def catReverse (l : Six) : Six := ![l 5,l 4,l 3,l 2,l 1,l 0,l 8,l 7,l 6]
def reverseQuartet : Fin 15 → Fin 15 :=
  ![14,13,9,12,8,5,11,7,4,2,10,6,3,1,0]

lemma catReverse_positive {l : Six} (h : Positive l) : Positive (catReverse l) := by
  intro i
  fin_cases i <;> simp [catReverse] <;> apply h
lemma catReverse_I (l : Six) (q : Fin 15) :
    catI (catReverse l) q=catI l (reverseQuartet q) := by
  fin_cases q <;> simp [catI,catReverse,reverseQuartet] <;> ring
lemma catReverse_P (l : Six) (q : Fin 15) :
    catP (catReverse l) q=catP l (reverseQuartet q) := by
  fin_cases q <;> simp [catP,catReverse,reverseQuartet] <;> ring
lemma catReverse_same {l m : Six} (h : catSame l m) :
    catSame (catReverse l) (catReverse m) := by
  intro q
  rw [catReverse_I,catReverse_P,catReverse_I,catReverse_P]
  exact h (reverseQuartet q)
lemma catReverse_twice (l : Six) : catReverse (catReverse l)=l := by
  funext i
  fin_cases i <;> simp [catReverse]
lemma catReverse_homothetic {l m : Six} (h : Homothetic (catReverse l) (catReverse m)) :
    Homothetic l m := by
  obtain ⟨r,hr,h⟩ := h
  have h0:=h 0; have h1:=h 1; have h2:=h 2; have h3:=h 3; have h4:=h 4
  have h5:=h 5; have h6:=h 6; have h7:=h 7; have h8:=h 8
  norm_num [catReverse] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨r,hr,?_⟩
  intro i
  fin_cases i <;> assumption

/-- The unequal-cherry theorem is invariant under reversing the caterpillar. -/
theorem cat_rigid_left_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 0 ≠ l 1) (h : catSame l m) : Homothetic l m := by
  apply catReverse_homothetic
  apply cat_rigid_unequal (catReverse_positive hl) (catReverse_positive hm)
  · simpa [catReverse] using Ne.symm hne
  · exact catReverse_same h

def balSwapA (l : Six) : Six := ![l 4,l 5,l 2,l 3,l 0,l 1,l 8,l 7,l 6]
def balSwapAQ : Fin 15 → Fin 15 :=
  ![14,8,12,9,13,5,6,10,1,3,7,11,2,4,0]
def balSwapB (l : Six) : Six := ![l 0,l 1,l 4,l 5,l 2,l 3,l 6,l 8,l 7]
def balSwapBQ : Fin 15 → Fin 15 :=
  ![5,1,3,2,4,0,8,9,6,7,12,13,10,11,14]

lemma balSwapA_positive {l : Six} (h : Positive l) : Positive (balSwapA l) := by
  intro i
  fin_cases i <;> simp [balSwapA] <;> apply h
lemma balSwapB_positive {l : Six} (h : Positive l) : Positive (balSwapB l) := by
  intro i
  fin_cases i <;> simp [balSwapB] <;> apply h
lemma balSwapA_same {l m : Six} (h : balSame l m) : balSame (balSwapA l) (balSwapA m) := by
  intro q
  have hh := h (balSwapAQ q)
  fin_cases q <;> norm_num [balSwapAQ,balSwapA,balI,balP] at hh ⊢ <;> nlinarith [hh]
lemma balSwapB_same {l m : Six} (h : balSame l m) : balSame (balSwapB l) (balSwapB m) := by
  intro q
  have hh := h (balSwapBQ q)
  fin_cases q <;> norm_num [balSwapBQ,balSwapB,balI,balP] at hh ⊢ <;> nlinarith [hh]

lemma balSwapA_homothetic {l m : Six} (h : Homothetic (balSwapA l) (balSwapA m)) :
    Homothetic l m := by
  obtain ⟨r,hr,h⟩ := h
  have h0:=h 0; have h1:=h 1; have h2:=h 2; have h3:=h 3; have h4:=h 4
  have h5:=h 5; have h6:=h 6; have h7:=h 7; have h8:=h 8
  norm_num [balSwapA] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨r,hr,?_⟩
  intro i
  fin_cases i <;> assumption
lemma balSwapB_homothetic {l m : Six} (h : Homothetic (balSwapB l) (balSwapB m)) :
    Homothetic l m := by
  obtain ⟨r,hr,h⟩ := h
  have h0:=h 0; have h1:=h 1; have h2:=h 2; have h3:=h 3; have h4:=h 4
  have h5:=h 5; have h6:=h 6; have h7:=h 7; have h8:=h 8
  norm_num [balSwapB] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨r,hr,?_⟩
  intro i
  fin_cases i <;> assumption

end WeightedFit
