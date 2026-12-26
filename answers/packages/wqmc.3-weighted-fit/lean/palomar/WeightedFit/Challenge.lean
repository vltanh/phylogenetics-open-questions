module
public import Mathlib
@[expose] public section
open scoped BigOperators

namespace WeightedFit

-- Independent definitions; this file imports no proof-library module.

abbrev Six := Fin 9 → ℝ

def Positive (l : Six) : Prop := ∀ i, 0 < l i

def Homothetic (l m : Six) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ i, m i = r * l i

def catI (l : Six) : Fin 15 → ℝ :=
  ![l 6,
    l 6,
    l 6,
    l 6 + l 7,
    l 6 + l 7,
    l 6 + l 7 + l 8,
    l 7,
    l 7,
    l 7 + l 8,
    l 8,
    l 7,
    l 7,
    l 7 + l 8,
    l 8,
    l 8]

def catP (l : Six) : Fin 15 → ℝ :=
  ![l 0 + l 1 + l 2 + l 3 + l 7,
    l 0 + l 1 + l 2 + l 4 + l 7 + l 8,
    l 0 + l 1 + l 2 + l 5 + l 7 + l 8,
    l 0 + l 1 + l 3 + l 4 + l 8,
    l 0 + l 1 + l 3 + l 5 + l 8,
    l 0 + l 1 + l 4 + l 5,
    l 0 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 0 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 0 + l 2 + l 4 + l 5 + l 6,
    l 0 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 1 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 1 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 1 + l 2 + l 4 + l 5 + l 6,
    l 1 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 2 + l 3 + l 4 + l 5 + l 7]

def catSame (l m : Six) : Prop :=
  ∀ q, catI l q * catP m q = catI m q * catP l q

noncomputable def catWeight (l : Six) (q : Fin 15) : ℝ :=
  2 * catI l q / (catP l q + 2 * catI l q)

def balI (l : Six) : Fin 15 → ℝ :=
  ![l 6 + l 7,
    l 6,
    l 6,
    l 6,
    l 6,
    l 6 + l 8,
    l 7,
    l 7,
    l 8,
    l 8,
    l 7,
    l 7,
    l 8,
    l 8,
    l 7 + l 8]

def balP (l : Six) : Fin 15 → ℝ :=
  ![l 0 + l 1 + l 2 + l 3,
    l 0 + l 1 + l 2 + l 4 + l 7 + l 8,
    l 0 + l 1 + l 2 + l 5 + l 7 + l 8,
    l 0 + l 1 + l 3 + l 4 + l 7 + l 8,
    l 0 + l 1 + l 3 + l 5 + l 7 + l 8,
    l 0 + l 1 + l 4 + l 5,
    l 0 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 0 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 0 + l 2 + l 4 + l 5 + l 6 + l 7,
    l 0 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 1 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 1 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 1 + l 2 + l 4 + l 5 + l 6 + l 7,
    l 1 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 2 + l 3 + l 4 + l 5]

def balSame (l m : Six) : Prop :=
  ∀ q, balI l q * balP m q = balI m q * balP l q

noncomputable def balWeight (l : Six) (q : Fin 15) : ℝ :=
  2 * balI l q / (balP l q + 2 * balI l q)

def fibre (t : ℝ) : Six :=
  ![1-25*t, 1-25*t, 12+15*t, 12+33*t, 1+29*t, 1+29*t, 1, 1+2*t, 1+4*t]

noncomputable def profile : Fin 15 → ℝ :=
  ![2/29,2/19,2/19,1/5,1/5,3/5,1/15,1/15,1/5,2/19,1/15,1/15,1/5,2/19,2/29]

noncomputable def weightedFit {Q : Type*} [finite : Fintype Q] (a b : Q → Fin 3) (u v : Q → ℝ) : ℝ :=
  (∑ q, (if a q = b q then 2 else -1) * u q * v q) /
  (∑ q, ((u q)^2 + (v q)^2))

noncomputable def localQuartetWeight (i p : ℝ) : ℝ := 2*i/(p+2*i)

def catMatched (l : Six) : Prop :=
  l 0 = l 1 ∧ l 4 = l 5 ∧ l 2 = l 0 + l 6 ∧ l 3 = l 4 + l 8

abbrev Seven := Fin 11 → ℝ

def PositiveSeven (l : Seven) : Prop := ∀ i, 0 < l i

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

def deleteAIndex : Fin 15 → Fin 35 :=
  ![20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]

def deleteGIndex : Fin 15 → Fin 35 :=
  ![0, 1, 2, 4, 5, 7, 10, 11, 13, 16, 20, 21, 23, 26, 30]

def CatChartCondition (l : Six) : Prop :=
  l 0 ≠ l 1 ∨ l 4 ≠ l 5 ∨
    (l 0 = l 1 ∧ l 4 = l 5 ∧ l 2 = l 0 + l 6 ∧ l 3 = l 4 + l 8)

def HomotheticSeven (l m : Seven) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ i, m i = r*l i

noncomputable def catSevenWeight (l : Seven) (q : Fin 35) : ℝ :=
  localQuartetWeight (catSevenI l q) (catSevenP l q)

end WeightedFit

namespace WeightedFitChallenge
open WeightedFit

theorem weightedFit_one_iff {Q : Type*} [finite : Fintype Q] [nonempty : Nonempty Q]
    (a b : Q → Fin 3) (u v : Q → ℝ)
    (hu : ∀ q, 0<u q) (hv : ∀ q, 0<v q) :
    weightedFit a b u v=1 ↔ ∀ q, a q=b q ∧ u q=v q := by
  sorry

theorem fibre_positive_iff (t : ℝ) :
    Positive (fibre t) ↔ -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25 := by
  sorry

theorem fibre_profile (t : ℝ) (ht : -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25)
    (q : Fin 15) : catWeight (fibre t) q = profile q := by
  sorry

theorem fibre_homothetic_iff (s t : ℝ) : Homothetic (fibre s) (fibre t) ↔ s=t := by
  sorry

theorem fibre_fit_one (s t : ℝ)
    (hs : -(1:ℝ)/29 < s ∧ s < (1:ℝ)/25)
    (ht : -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25)
    (a : Fin 15 → Fin 3) :
    weightedFit a a (catWeight (fibre s)) (catWeight (fibre t)) = 1 := by
  sorry

theorem cat_rigid_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 4 ≠ l 5) (h : catSame l m) : Homothetic l m := by
  sorry

theorem cat_rigid_left_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 0 ≠ l 1) (h : catSame l m) : Homothetic l m := by
  sorry

theorem bal_rigid_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 4 ≠ l 5) (h : balSame l m) : Homothetic l m := by
  sorry

theorem cat_rigid_matched {l m : Six} (hl : Positive l) (hm : Positive m)
    (hmat : catMatched l) (h : catSame l m) : Homothetic l m := by
  sorry

theorem balanced_weights_iff {l m : Six} (hl : Positive l) (hm : Positive m) :
    (∀ q, balWeight l q=balWeight m q) ↔ Homothetic l m := by
  sorry

theorem balanced_fit_one_iff {l m : Six} (hl : Positive l) (hm : Positive m)
    (a : Fin 15 → Fin 3) :
    weightedFit a a (balWeight l) (balWeight m)=1 ↔ Homothetic l m := by
  sorry

theorem seven_weights_iff {l m : Seven} (hl : PositiveSeven l) (hm : PositiveSeven m) :
    (∀ q, catSevenWeight l q=catSevenWeight m q) ↔ HomotheticSeven l m := by
  sorry

theorem seven_fit_one_iff {l m : Seven} (hl : PositiveSeven l) (hm : PositiveSeven m)
    (a : Fin 35 → Fin 3) :
    weightedFit a a (catSevenWeight l) (catSevenWeight m)=1 ↔ HomotheticSeven l m := by
  sorry

theorem internal_attachment_recover
    (a b t a' b' t' K₁ K₂ : ℝ)
    (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (ha' : 0<a') (hb' : 0<b') (ht' : 0<t')
    (hK₁ : 0<K₁) (hK₂ : 0<K₂)
    (hsum : a+b=a'+b')
    (h₁ : localQuartetWeight a (K₁+t+b)=localQuartetWeight a' (K₁+t'+b'))
    (h₂ : localQuartetWeight b (K₂+t+a)=localQuartetWeight b' (K₂+t'+a')) :
    a=a' ∧ b=b' ∧ t=t' := by
  sorry

theorem pendant_attachment_recover
    (a b t a' b' t' K : ℝ)
    (hden : K+a+t+2*b≠0) (hden' : K+a'+t'+2*b'≠0)
    (hsum : a+b=a'+b') (htip : b+t=b'+t')
    (hw : localQuartetWeight b (K+a+t)=localQuartetWeight b' (K+a'+t')) :
    a=a' ∧ b=b' ∧ t=t' := by
  sorry

end WeightedFitChallenge
