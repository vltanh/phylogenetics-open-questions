module

public import NelpRecognition.Forms

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

variable {A : Type} {n : ℕ}

theorem straddling (C : Finset A) (x : ℝ) (f g : A → ℝ)
    (low : ∃ i ∈ C, f i ≤ x) (high : ∃ i ∈ C, x ≤ f i)
    (ord : ∀ i ∈ C, ∀ j ∈ C, f i ≤ f j ↔ g i ≤ g j) :
    ∃ a ∈ C, ∃ b ∈ C, ∀ i ∈ C, signMatch (x - f i) ((g a + g b) / 2 - g i) := by
  obtain ⟨a,ha,left⟩ := exists_max_image (C.filter (fun i => f i ≤ x)) f
    (by obtain ⟨i,hi,h⟩ := low; exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
  obtain ⟨b,hb,right⟩ := exists_min_image (C.filter (fun i => x ≤ f i)) f
    (by obtain ⟨i,hi,h⟩ := high; exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
  obtain ⟨ma,la⟩ := mem_filter.mp ha
  obtain ⟨mb,lb⟩ := mem_filter.mp hb
  have ab := (ord a ma b mb).mp (la.trans lb)
  refine ⟨a,ma,b,mb,?_⟩
  intro i mi
  have l (h : f i ≤ x) := (ord i mi a ma).mp (left i (mem_filter.mpr ⟨mi,h⟩))
  have r (h : x ≤ f i) := (ord b mb i mi).mp (right i (mem_filter.mpr ⟨mi,h⟩))
  rcases lt_trichotomy (f i) x with h|h|h
  · have lt := lt_of_not_ge (mt (ord b mb i mi).mpr (not_le.mpr (h.trans_le lb)))
    have le := l h.le
    unfold signMatch
    constructor <;> constructor <;> intro <;> linarith
  · have le := l h.le
    have ge := r h.ge
    unfold signMatch
    constructor <;> constructor <;> intro <;> linarith
  · have lt := lt_of_not_ge (mt (ord i mi a ma).mpr (not_le.mpr (la.trans_lt h)))
    have ge := r h.le
    unfold signMatch
    constructor <;> constructor <;> intro <;> linarith

lemma value_cast (u : Form n) (z : Fin n → ℚ) :
    (atRat u z : ℝ) = value u (liftRat z) := by
  simp [value,atRat,liftRat]

lemma value_sub (a b : Form n) (x : Fin n → ℝ) :
    value (a-b) x = value a x - value b x := by
  simp [value,sub_mul,Finset.sum_sub_distrib]
  ring

lemma value_cut (u : Form (n+1)) (x : Fin n → ℝ) :
    value (cut u) x = -value (part u) x / (u.2 0 : ℝ) := by
  simp [value,cut,part,neg_div,div_mul_eq_mul_div,Finset.sum_div,
    add_div,add_comm]

private theorem scaled_sign {x y : ℝ} (h : signMatch x y) (a : ℝ) :
    signMatch (a*x) (a*y) := by
  simp only [signMatch, mul_nonneg_iff, mul_nonpos_iff, h.1, h.2, and_self]

private theorem split_value (u : Form (n+1)) (x : Fin (n+1) → ℝ)
    (h : (u.2 0 : ℝ) ≠ 0) :
    value u x = (u.2 0 : ℝ) * (x 0 - value (cut u) (fun i => x i.succ)) := by
  rw [value_cut]
  unfold value
  rw [Fin.sum_univ_succ]
  simp only [part]
  field_simp
  ring

theorem rational_sample (M : ℚ) (P : Finset (Form n)) (x : Fin n → ℝ) (h : inRange M x) :
    ∃ y ∈ samples M n P, ∀ u ∈ P, signMatch (value u x) (value u (liftRat y)) := by
  induction n with
  | zero =>
    refine ⟨0,by simp [samples],?_⟩
    intro u _
    simp [value, signMatch]
  | succ n ih =>
    let a : Fin n → ℝ := fun i => x i.succ
    obtain ⟨z,hz,ok⟩ := ih (lowerForms P M) a (fun i => h i.succ)
    let C := cuts P M
    let f (u : Form n) := value u a
    let g (u : Form n) := value u (liftRat z)
    have low : ∃ i ∈ C, f i ≤ x 0 :=
      ⟨(0,0),by simp [C,cuts],by simpa [f,value] using (h 0).1⟩
    have high : ∃ i ∈ C, x 0 ≤ f i :=
      ⟨(M,0),by simp [C,cuts],by simpa [f,value] using (h 0).2⟩
    have ord (i) (hi : i ∈ C) (j) (hj : j ∈ C) : f i ≤ f j ↔ g i ≤ g j := by
      have good := (ok (i-j) (mem_union_right _
        (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩))).2
      simpa only [value_sub,sub_nonpos] using good
    obtain ⟨l,hl,r,hr,signs⟩ := straddling C (x 0) f g low high ord
    let y := Fin.cons (α := fun _ => ℚ) ((atRat l z + atRat r z) / 2) z
    refine ⟨y,mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨(l,r),mem_product.mpr ⟨hl,hr⟩,rfl⟩⟩,?_⟩
    intro u hu
    have tail : (fun i : Fin n => liftRat y i.succ) = liftRat z := by
      funext i
      simp [liftRat,y]
    have head : liftRat y 0 = (g l + g r) / 2 := by
      simp [y,liftRat,g,atRat,value]
    by_cases e : (u.2 0 : ℝ) = 0
    · have split (t : Fin (n+1) → ℝ) :
          value u t = value (part u) (fun i => t i.succ) := by
        unfold value
        rw [Fin.sum_univ_succ]
        simp [part,e]
      rw [split,split,tail]
      exact ok _ (mem_union_left _ (mem_image_of_mem part hu))
    rw [split_value u _ e,split_value u _ e,tail,head]
    exact scaled_sign (signs (cut u) (by simp [C,cuts,mem_image_of_mem cut hu])) _

end NelpRecognition
