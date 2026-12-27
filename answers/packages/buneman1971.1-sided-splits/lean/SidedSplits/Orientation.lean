module
public import SidedSplits.Core
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X]
variable {g A : Finset X} {D : Dissimilarity X} {t r : ℝ} {a b c d : X}

private theorem finiteContrasts (g A : Finset X) (D : Dissimilarity X) (t : ℝ) :
    Set.Finite {r | ∃ a b c d, a ∈ A ∧ b ∈ A ∧ c ∈ g \ A ∧ d ∈ g \ A ∧
      r = contrast D t a b c d} := by
  have h := A.finite_toSet.prod (A.finite_toSet.prod
    ((g \ A).finite_toSet.prod (g \ A).finite_toSet))
  apply (h.image (fun p => contrast D t p.1 p.2.1 p.2.2.1 p.2.2.2)).subset
  rintro _ ⟨i,j,k,l,hi,hj,hk,hl,rfl⟩
  exact ⟨(i,j,k,l),⟨hi,hj,hk,hl⟩,rfl⟩

theorem score_le (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ g \ A) (hd : d ∈ g \ A) :
    score g D t A ≤ contrast D t a b c d :=
  csInf_le (finiteContrasts g A D t).bddBelow ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩

private theorem scoreWitness (hA : ProperSide g A) (D : Dissimilarity X) (t : ℝ) :
    ∃ a b c d, a ∈ A ∧ b ∈ A ∧ c ∈ g \ A ∧ d ∈ g \ A ∧
      score g D t A = contrast D t a b c d := by
  have h := finiteContrasts g A D t
  obtain ⟨i,hi⟩ := hA.2.1
  obtain ⟨j,hj⟩ := hA.2.2
  exact h.isClosed.csInf_mem ⟨_,i,i,j,j,hi,hi,hj,hj,rfl⟩ h.bddBelow

theorem le_score (hA : ProperSide g A)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ g \ A, ∀ d ∈ g \ A, r ≤ contrast D t a b c d) :
    r ≤ score g D t A := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,e⟩ := scoreWitness hA D t
  rw [e]
  exact h i hi j hj k hk l hl

omit [DecidableEq X] in
private theorem finitePairs (A B : Finset X) (D : Dissimilarity X) :
    Set.Finite {r | ∃ a ∈ A, ∃ c ∈ B, r = D a c} := by
  apply ((A.finite_toSet.prod B.finite_toSet).image (fun p => D p.1 p.2)).subset
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact ⟨(i,j),⟨hi,hj⟩,rfl⟩

theorem gap_le (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ g \ A) (hd : d ∈ A) :
    globalGap g D A ≤ D a c - D b d :=
  sub_le_sub (csInf_le (finitePairs A (g \ A) D).bddBelow ⟨a,ha,c,hc,rfl⟩)
    (le_csSup (finitePairs A A D).bddAbove ⟨b,hb,d,hd,rfl⟩)

theorem le_gap (hA : ProperSide g A)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ g \ A, ∀ d ∈ A, r ≤ D a c - D b d) :
    r ≤ globalGap g D A := by
  obtain ⟨i,hi⟩ := hA.2.1
  obtain ⟨j,hj⟩ := hA.2.2
  rw [globalGap, le_sub_iff_add_le]
  refine le_csInf ⟨D i j,i,hi,j,hj,rfl⟩ ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [← le_sub_iff_add_le']
  refine csSup_le ⟨D i i,i,hi,i,hi,rfl⟩ ?_
  rintro _ ⟨u,hu,v,hv,rfl⟩
  linarith only [h x hx u hu y hy v hv]

private theorem gapContrast (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ g \ A) (hd : d ∈ g \ A) :
    (1-t)*score g D 0 A + t*globalGap g D A ≤ contrast D t a b c d := by
  calc
    _ ≤ (1-t)*contrast D 0 a b c d + t*(D a c-D a b) :=
      add_le_add (mul_le_mul_of_nonneg_left (score_le ha hb hc hd) (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left (gap_le ha ha hc hb) ht0)
    _ = _ := by unfold contrast; ring

theorem gapWeight_univ_le [Fintype X] (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ univ \ A) (hd : d ∈ univ \ A) :
    gapWeight univ D t A ≤ max 0 (contrast D t a b c d) := by
  have hA : ProperSide univ A := ⟨subset_univ _,⟨a,ha⟩,⟨c,hc⟩⟩
  rw [gapWeight,ite_eq_left hA]
  exact max_le_max le_rfl (gapContrast ht0 ht1 ha hb hc hd)

private theorem sidePositive :
    0 < sideWeight g D t A ↔ ProperSide g A ∧ 0 < score g D t A := by
  by_cases h : ProperSide g A <;> simp [sideWeight,h,lt_max_iff]

private theorem gapPositive (h : 0 < gapWeight g D t A) :
    ProperSide g A ∧ 0 < (1-t)*score g D 0 A + t*globalGap g D A := by
  by_cases hA : ProperSide g A <;> simp_all [gapWeight,lt_max_iff]

private theorem noCross {C : Finset X} (hA : A ⊆ g) (hC : C ⊆ g)
    (posA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ g \ A, ∀ d ∈ g \ A, 0 < contrast D t a b c d)
    (posC : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ g \ C, ∀ d ∈ g \ C, 0 < contrast D t a b c d) :
    ¬ Crosses g A C := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩
  obtain ⟨iA,iC⟩ := mem_inter.mp hi
  obtain ⟨jA,jC⟩ := mem_sdiff.mp hj
  obtain ⟨kC,kA⟩ := mem_sdiff.mp hk
  obtain ⟨lg,lAC⟩ := mem_sdiff.mp hl
  have u := posA i iA j jA k (mem_sdiff.mpr ⟨hC kC,kA⟩) l
    (mem_sdiff.mpr ⟨lg,fun h => lAC (mem_union_left _ h)⟩)
  have v := posC i iC k kC j (mem_sdiff.mpr ⟨hA jA,jC⟩) l
    (mem_sdiff.mpr ⟨lg,fun h => lAC (mem_union_right _ h)⟩)
  unfold contrast at u v
  linarith only [u,v]

theorem global_gap_compatibility (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A C : Finset X)
    (hA : 0 < gapWeight ground D t A) (hC : 0 < gapWeight ground D t C) :
    ¬ Crosses ground A C := by
  obtain ⟨pA,x⟩ := gapPositive hA
  obtain ⟨pC,y⟩ := gapPositive hC
  exact noCross (D := D) (t := t) pA.1 pC.1
    (fun _ hi _ hj _ hk _ hl => x.trans_le (gapContrast ht0 ht1 hi hj hk hl))
    (fun _ hi _ hj _ hk _ hl => y.trans_le (gapContrast ht0 ht1 hi hj hk hl))

theorem positive_compatible (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (A C : Finset X) (hA : 0 < sideWeight ground D t A)
    (hC : 0 < sideWeight ground D t C) : ¬ Crosses ground A C := by
  obtain ⟨pA,x⟩ := sidePositive.mp hA
  obtain ⟨pC,y⟩ := sidePositive.mp hC
  exact noCross (D := D) (t := t) pA.1 pC.1
    (fun _ hi _ hj _ hk _ hl => x.trans_le (score_le hi hj hk hl))
    (fun _ hi _ hj _ hk _ hl => y.trans_le (score_le hi hj hk hl))

theorem symmetric_score (ground : Finset X) (D : Dissimilarity X)
    (hD : IsDissimilarity D) (A : Finset X) (hA : ProperSide ground A) :
    score ground D 0 A = bunemanScore ground D A ∧
    score ground D 0 A = score ground D 0 (ground \ A) := by
  constructor
  · have e (i j k l : X) : contrast D 0 i j k l =
        (D i k + D j l - D i j - D k l) / 2 := by unfold contrast; ring
    simp only [score,bunemanScore,e]
  · have flip (i j k l : X) : contrast D 0 i j k l = contrast D 0 k l i j := by
      unfold contrast
      rw [hD.2.2 i k,hD.2.2 j l]
      ring
    unfold score
    rw [Finset.sdiff_sdiff_eq_self hA.1]
    apply congrArg sInf
    ext x
    constructor <;> rintro ⟨i,j,k,l,hi,hj,hk,hl,rfl⟩ <;>
      exact ⟨k,l,i,j,hk,hl,hi,hj,flip i j k l⟩

theorem one_sided_score (ground : Finset X) (D : Dissimilarity X)
    (A C : Finset X) (hA : ProperSide ground A) (hC : ProperSide ground C) :
    (0 < sideWeight ground D 1 A ↔ StrictBall ground D A) ∧
    (StrictBall ground D A → StrictBall ground D C →
      (A ∩ C).Nonempty → A ⊆ C ∨ C ⊆ A) := by
  constructor
  · rw [sidePositive]
    constructor
    · rintro ⟨_,h⟩ i hi j hj k hk
      have pos := h.trans_le (score_le hi hj hk hk)
      simpa [contrast,sub_pos] using pos
    · intro ball
      refine ⟨hA,?_⟩
      obtain ⟨i,j,k,l,hi,hj,hk,_,e⟩ := scoreWitness hA D 1
      rw [e]
      simpa [contrast,sub_pos] using ball i hi j hj k hk
  · rintro ballA ballC ⟨i,hi⟩
    obtain ⟨iA,iC⟩ := mem_inter.mp hi
    by_contra! h
    obtain ⟨j,jA,jC⟩ := not_subset.mp h.1
    obtain ⟨k,kC,kA⟩ := not_subset.mp h.2
    exact (ballA i iA j jA k (mem_sdiff.mpr ⟨hC.1 kC,kA⟩)).not_ge
      (ballC i iC k kC j (mem_sdiff.mpr ⟨hA.1 jA,jC⟩)).le

theorem positive_parameters (ground : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t u v : ℝ) (htu : t ≤ u) (huv : u ≤ v)
    (ht : 0 < sideWeight ground D t A) (hv : 0 < sideWeight ground D v A) :
    0 < sideWeight ground D u A := by
  obtain ⟨pA,x⟩ := sidePositive.mp ht
  have y := (sidePositive.mp hv).2
  refine sidePositive.mpr ⟨pA,?_⟩
  obtain ⟨i,j,k,l,hi,hj,hk,hl,e⟩ := scoreWitness pA D u
  rw [e]
  rcases le_total (D j l - D k l) (D i k - D i j) with h|h
  · refine (x.trans_le (score_le hi hj hk hl)).trans_le ?_
    unfold contrast
    linarith only [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr h)]
  · refine (y.trans_le (score_le hi hj hk hl)).trans_le ?_
    unfold contrast
    linarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr h)]

end SidedSplits
