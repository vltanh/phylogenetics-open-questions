module
public import GuideQuartet.GroupCosts

@[expose] public section
namespace GuideQuartet
open Finset
open scoped BigOperators

def siteWeight (b w : ℚ) (p : Fin 4) : ℚ :=
  if p = 0 then 3*b else if p = 1 then w else b

def localDist (b w : ℚ) (i j : ℕ) : ℚ :=
  ∑ p : Fin 4, if localState p i = localState p j then 0 else siteWeight b w p

def groupLoad (b w : ℚ) (i : ℕ) : ℚ :=
  ∑ p : Fin 4, if localState p i then siteWeight b w p else 0

def groupedMatrix (m : ℕ) (b w : ℚ) (i j : ℕ) : ℚ :=
  ∑ g ∈ range m, ∑ p : Fin 4,
    if groupSite g p i = groupSite g p j then 0 else siteWeight b w p

theorem localDist_symm (b w : ℚ) (i j : ℕ) : localDist b w i j = localDist b w j i := by
  simp [localDist, eq_comm]

theorem groupedMatrix_same (m : ℕ) (b w : ℚ) (i j : ℕ)
    (hi : i < 4*m) (he : i/4 = j/4) :
    groupedMatrix m b w i j = localDist b w (i%4) (j%4) := by
  unfold groupedMatrix
  rw [sum_eq_single_of_mem (i/4) (mem_range.mpr (by omega))]
  · simp [groupSite, he, localDist]
  · intro g _ hg
    have hh : i/4 ≠ g := Ne.symm hg
    simp [groupSite, hh, ← he]

theorem groupedMatrix_other (m : ℕ) (b w : ℚ) (i j : ℕ)
    (hi : i < 4*m) (hj : j < 4*m) (hne : i/4 ≠ j/4) :
    groupedMatrix m b w i j = groupLoad b w (i%4) + groupLoad b w (j%4) := by
  let row (g : ℕ) := ∑ p : Fin 4,
    if groupSite g p i = groupSite g p j then 0 else siteWeight b w p
  have mi : i/4 ∈ range m := mem_range.mpr (by omega)
  have mj : j/4 ∈ range m := mem_range.mpr (by omega)
  change (∑ g ∈ range m, row g) = _
  rw [← sum_erase_add _ _ mi, ← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm hne, mj⟩)]
  have hz : ∑ g ∈ ((range m).erase (i/4)).erase (j/4), row g = 0 := by
    apply sum_eq_zero
    intro g hg
    have hjg := Ne.symm (mem_erase.mp hg).1
    have hig := Ne.symm (mem_erase.mp (mem_erase.mp hg).2).1
    simp [row, groupSite, hig, hjg]
  rw [hz, zero_add, add_comm]
  congr 1
  · unfold row groupLoad
    simp only [groupSite, if_pos rfl, if_neg (Ne.symm hne)]
    apply sum_congr rfl
    intro p _
    cases localState p (i%4) <;> simp
  · unfold row groupLoad
    simp only [groupSite, if_pos rfl, if_neg hne]
    apply sum_congr rfl
    intro p _
    cases localState p (j%4) <;> simp

theorem groupLoad_ge (b w : ℚ) (hb : 0 ≤ b) (hw : 0 ≤ w) (i : ℕ) :
    3*b ≤ groupLoad b w i := by
  rw [groupLoad, Fin.sum_univ_four]
  norm_num [siteWeight, localState]
  split_ifs <;> linarith

theorem groupedMatrix_separation (m : ℕ) (b w : ℚ) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (i j : ℕ) (hi : i < 4*m) (hj : j < 4*m) (h : i/4 ≠ j/4) :
    6*b ≤ groupedMatrix m b w i j := by
  rw [groupedMatrix_other _ _ _ _ _ hi hj h]
  linarith [groupLoad_ge b w hb hw (i%4), groupLoad_ge b w hb hw (j%4)]

private theorem constant_image (m g : ℕ) (hg : g < m) (hm : m = 1) :
    ((range (4*m)).image (groupSite g 0)).card = 1 := by
  have hg0 : g = 0 := by omega
  subst g
  subst m
  have he : (range 4).image (groupSite 0 0) = {true} := by
    ext c
    simp only [mem_image, mem_range, mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa [localState] using groupSite_in_group 0 0 hi
    · rintro rfl
      exact ⟨0, by decide, rfl⟩
  simp [he]

private theorem nonconstant_image (m g : ℕ) (hg : g < m) (p : Fin 4)
    (hn : ¬(p = 0 ∧ m = 1)) :
    ((range (4*m)).image (groupSite g p)).card = 2 := by
  obtain ⟨i, hi, j, hj, hf, ht⟩ := groupSite_nonconstant m g hg p hn
  have e : (range (4*m)).image (groupSite g p) = univ := by
    ext c
    cases c
    · simpa only [mem_univ, iff_true] using mem_image.mpr ⟨i, hi, hf⟩
    · simpa only [mem_univ, iff_true] using mem_image.mpr ⟨j, hj, ht⟩
  simp [e]

theorem matrix_matching_weights (m k : ℕ) :
    matrix m k none = groupedMatrix m (k+1 : ℕ) k := by
  funext i j
  rw [matrix, groupData_sum]
  unfold groupedMatrix
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro p _
  by_cases h : groupSite g p i = groupSite g p j <;> fin_cases p <;>
    simp [h, siteCopies, siteWeight, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul] <;> ring

theorem matrix_weighted_guide (m k : ℕ) :
    matrix m k (some (wrongGuide m)) = groupedMatrix m (k+1 : ℕ) (2*k/3) := by
  funext i j
  rw [matrix, groupData_sum]
  unfold groupedMatrix
  apply sum_congr rfl
  intro g hg
  have hg' := mem_range.mp hg
  apply sum_congr rfl
  intro p _
  by_cases he : groupSite g p i = groupSite g p j
  · simp [he]
  · simp only [he, if_false, nsmul_eq_mul]
    rw [wrongGuide_site_cost m g hg']
    by_cases h : p = 0 ∧ m = 1
    · obtain ⟨rfl, hm⟩ := h
      rw [constant_image m g hg' hm]
      simp [siteCopies, siteWeight, hm]
      ring
    · rw [nonconstant_image m g hg' p h]
      fin_cases p <;>
        simp [siteCopies, siteWeight, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul] at h ⊢ <;>
        norm_num [h] <;> ring

end GuideQuartet
