module
public import SidedSplits.Orientation
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X]
variable {g A : Finset X} {D E : Dissimilarity X} {t e : ℝ}

private theorem weightedBound {p q x y u v r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (one : p + q = 1) (hx : x - u ≤ r) (hy : y - v ≤ r) :
    (p*x + q*y) - (p*u + q*v) ≤ r := by
  calc
    _ = p*(x-u) + q*(y-v) := by ring
    _ ≤ p*r + q*r := add_le_add (mul_le_mul_of_nonneg_left hx hp)
      (mul_le_mul_of_nonneg_left hy hq)
    _ = _ := by rw [← add_mul,one,one_mul]

omit [DecidableEq X] in
private theorem distanceBound {a b c d : X}
    (hbound : ∀ x ∈ g, ∀ y ∈ g, |D x y - E x y| ≤ e)
    (ha : a ∈ g) (hb : b ∈ g) (hc : c ∈ g) (hd : d ∈ g) :
    (D a b - D c d) - (E a b - E c d) ≤ 2*e := by
  linarith only [(abs_le.mp (hbound a ha b hb)).2,(abs_le.mp (hbound c hc d hd)).1]

private theorem scoreBound (hA : ProperSide g A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbound : ∀ x ∈ g, ∀ y ∈ g, |D x y - E x y| ≤ e) :
    score g D t A - score g E t A ≤ 2*e := by
  rw [sub_le_comm]
  apply le_score hA
  intro a ha b hb c hc d hd
  have hg := (mem_sdiff.mp hc).1
  have hk := (mem_sdiff.mp hd).1
  rw [sub_le_comm]
  refine le_trans (sub_le_sub (score_le (t := t) ha hb hc hd) le_rfl) ?_
  unfold contrast
  exact weightedBound (by linarith only [ht0]) (by linarith only [ht1]) (by ring)
    (distanceBound hbound (hA.1 ha) hg (hA.1 ha) (hA.1 hb))
    (distanceBound hbound (hA.1 hb) hk hg hk)

private theorem gapBound (hA : ProperSide g A)
    (hbound : ∀ x ∈ g, ∀ y ∈ g, |D x y - E x y| ≤ e) :
    globalGap g D A - globalGap g E A ≤ 2*e := by
  rw [sub_le_comm]
  apply le_gap hA
  intro a ha b hb c hc d hd
  rw [sub_le_comm]
  refine le_trans (sub_le_sub (gap_le ha hb hc hd) le_rfl) ?_
  exact distanceBound hbound (hA.1 ha) (mem_sdiff.mp hc).1 (hA.1 hb) (hA.1 hd)

omit [DecidableEq X] in
private theorem reverseBound
    (hbound : ∀ x ∈ g, ∀ y ∈ g, |D x y - E x y| ≤ e) :
    ∀ x ∈ g, ∀ y ∈ g, |E x y - D x y| ≤ e := by
  intro x hx y hy
  rw [abs_sub_comm]
  exact hbound x hx y hy

private theorem clippedBound {x y r : ℝ} (u : x-y ≤ r) (v : y-x ≤ r) :
    |max 0 x - max 0 y| ≤ r := by
  rw [max_comm 0 x,max_comm 0 y]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.mpr ⟨by linarith,u⟩)

theorem score_stable (ground : Finset X) (D E : Dissimilarity X)
    (A : Finset X) (t e : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e)
    (hbound : ∀ x ∈ ground, ∀ y ∈ ground, |D x y - E x y| ≤ e) :
    |sideWeight ground D t A - sideWeight ground E t A| ≤ 2 * e := by
  by_cases hA : ProperSide ground A
  · rw [sideWeight,sideWeight,ite_eq_left hA,ite_eq_left hA]
    exact clippedBound (scoreBound hA ht0 ht1 hbound)
      (scoreBound hA ht0 ht1 (reverseBound hbound))
  · simp only [sideWeight,ite_eq_right hA,sub_self,abs_zero]; positivity

theorem globalGap_stable (ground : Finset X) (D E : Dissimilarity X)
    (A : Finset X) (e : ℝ) (hA : ProperSide ground A)
    (hbound : ∀ x ∈ ground, ∀ y ∈ ground, |D x y - E x y| ≤ e) :
    |globalGap ground D A - globalGap ground E A| ≤ 2 * e := by
  have h := gapBound hA (reverseBound hbound)
  exact abs_le.mpr ⟨by linarith only [h],gapBound hA hbound⟩

private theorem gapWeightBound (hA : ProperSide g A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbound : ∀ x ∈ g, ∀ y ∈ g, |D x y - E x y| ≤ e) :
    ((1-t)*score g D 0 A + t*globalGap g D A) -
      ((1-t)*score g E 0 A + t*globalGap g E A) ≤ 2*e :=
  weightedBound (sub_nonneg.mpr ht1) ht0 (by ring)
    (scoreBound hA le_rfl zero_le_one hbound) (gapBound hA hbound)

theorem gapWeight_stable (ground : Finset X) (D E : Dissimilarity X)
    (A : Finset X) (t e : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e)
    (hbound : ∀ x ∈ ground, ∀ y ∈ ground, |D x y - E x y| ≤ e) :
    |gapWeight ground D t A - gapWeight ground E t A| ≤ 2 * e := by
  by_cases hA : ProperSide ground A
  · rw [gapWeight,gapWeight,ite_eq_left hA,ite_eq_left hA]
    exact clippedBound (gapWeightBound hA ht0 ht1 hbound)
      (gapWeightBound hA ht0 ht1 (reverseBound hbound))
  · simp only [gapWeight,ite_eq_right hA,sub_self,abs_zero]; positivity

private theorem outsideSmall {small : Finset X} (h : small ⊆ g) :
    small \ (A ∩ small) ⊆ g \ A := by
  intro c hc
  obtain ⟨s,n⟩ := mem_sdiff.mp hc
  exact mem_sdiff.mpr ⟨h s,fun ha => n (mem_inter.mpr ⟨ha,s⟩)⟩

theorem score_restrict (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t : ℝ) (hsubset : small ⊆ ground)
    (hsmall : ProperSide small (A ∩ small)) :
    score ground D t A ≤ score small D t (A ∩ small) := by
  apply le_score hsmall
  intro a ha b hb c hc d hd
  exact score_le (mem_inter.mp ha).1 (mem_inter.mp hb).1
    (outsideSmall hsubset hc) (outsideSmall hsubset hd)

theorem globalGap_restrict (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (hsubset : small ⊆ ground) (hsmall : ProperSide small (A ∩ small)) :
    globalGap ground D A ≤ globalGap small D (A ∩ small) := by
  apply le_gap hsmall
  intro a ha b hb c hc d hd
  exact gap_le (mem_inter.mp ha).1 (mem_inter.mp hb).1
    (outsideSmall hsubset hc) (mem_inter.mp hd).1

theorem gapWeight_restrict (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hsubset : small ⊆ ground)
    (hsmall : ProperSide small (A ∩ small)) :
    gapWeight ground D t A ≤ gapWeight small D t (A ∩ small) := by
  rw [gapWeight,gapWeight,ite_eq_left hsmall]
  split
  · apply max_le_max le_rfl
    exact add_le_add
      (mul_le_mul_of_nonneg_left (score_restrict _ _ D A 0 hsubset hsmall) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (globalGap_restrict _ _ D A hsubset hsmall) ht0)
  · exact le_max_left _ _

theorem positive_restricts (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t : ℝ) (hsubset : small ⊆ ground)
    (hsmall : ProperSide small (A ∩ small)) (hpositive : 0 < sideWeight ground D t A) :
    0 < sideWeight small D t (A ∩ small) := by
  rw [sideWeight,ite_eq_left hsmall]
  apply hpositive.trans_le
  rw [sideWeight]
  split
  · exact max_le_max le_rfl (score_restrict _ _ D A t hsubset hsmall)
  · exact le_max_left _ _

omit [DecidableEq X] in
private theorem finiteTable (A : Finset X) (f : X → ℝ) :
    Set.Finite {r | ∃ i ∈ A, r = f i} := by
  apply (A.finite_toSet.image f).subset
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hi,rfl⟩

omit [DecidableEq X] in
private theorem tableMin (hA : A.Nonempty) (f : X → ℝ) :
    ∃ i ∈ A, sInf {r | ∃ a ∈ A, r = f a} = f i := by
  have h := finiteTable A f
  obtain ⟨i,hi⟩ := hA
  exact h.isClosed.csInf_mem ⟨f i,i,hi,rfl⟩ h.bddBelow

omit [DecidableEq X] in
private theorem tableBound (f : X → ℝ) {i : X} (h : i ∈ A) :
    sInf {r | ∃ a ∈ A, r = f a} ≤ f i :=
  csInf_le (finiteTable A f).bddBelow ⟨i,h,rfl⟩

omit [DecidableEq X] in
private theorem rowBound {B : Finset X} (f : X → X → ℝ) {i j : X}
    (hi : i ∈ A) (hj : j ∈ B) :
    sInf {r | ∃ a ∈ A, ∃ b ∈ B, r = f a b} ≤ f i j := by
  refine csInf_le ?_ ⟨i,hi,j,hj,rfl⟩
  have h := (A.finite_toSet.prod B.finite_toSet).image (fun p => f p.1 p.2)
  apply Set.Finite.bddBelow
  apply h.subset
  rintro _ ⟨k,hk,l,hl,rfl⟩
  exact ⟨(k,l),⟨hk,hl⟩,rfl⟩

theorem separated_score (ground : Finset X) (D : Dissimilarity X) (A : Finset X)
    (hA : ProperSide ground A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score ground D t A = sInf {r | ∃ b ∈ A, ∃ c ∈ ground \ A,
      r = (1 + t) / 2 * leftTable D A b c +
          (1 - t) / 2 * rightTable D (ground \ A) b c} := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := hA.2.1
    obtain ⟨j,hj⟩ := hA.2.2
    refine le_csInf ⟨_,i,hi,j,hj,rfl⟩ ?_
    rintro _ ⟨b,hb,c,hc,rfl⟩
    obtain ⟨a,ha,x⟩ := tableMin hA.2.1 (fun z => D z c - D z b)
    obtain ⟨d,hd,y⟩ := tableMin hA.2.2 (fun z => D b z - D c z)
    rw [leftTable,rightTable,x,y]
    exact score_le ha hb hc hd
  · apply le_score hA
    intro a ha b hb c hc d hd
    refine le_trans (rowBound (fun i j => (1 + t) / 2 * leftTable D A i j +
        (1 - t) / 2 * rightTable D (ground \ A) i j) hb hc) ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (tableBound (fun z => D z c - D z b) ha) (by linarith))
      (mul_le_mul_of_nonneg_left (tableBound (fun z => D b z - D c z) hd) (by linarith))

private theorem insertTable (f : X → ℝ) (x : X) (hA : A.Nonempty) :
    sInf {r | ∃ i ∈ insert x A, r = f i} = min (sInf {r | ∃ i ∈ A, r = f i}) (f x) := by
  have e : {r | ∃ i ∈ insert x A, r = f i} = insert (f x) {r | ∃ i ∈ A, r = f i} := by
    ext r
    simp
  obtain ⟨i,hi⟩ := hA
  rw [e,csInf_insert (finiteTable A f).bddBelow ⟨f i,i,hi,rfl⟩]
  exact min_comm _ _

theorem table_updates (D : Dissimilarity X) (A B : Finset X) (x b c : X)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    leftTable D (insert x A) b c = min (leftTable D A b c) (D x c - D x b) ∧
    rightTable D (insert x B) b c = min (rightTable D B b c) (D b x - D c x) := by
  exact ⟨insertTable (fun a => D a c - D a b) x hA,insertTable (fun d => D b d - D c d) x hB⟩

end SidedSplits
