module
public import ShiftSP.Defs
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J]

theorem sqNonneg (v : J → ℝ) : 0 ≤ sq v := by
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem choose [Nonempty I] (f : I → ℝ) :
    ∃ i, (Fintype.card I : ℝ)*f i ≤ ∑ j, f j := by
  obtain ⟨i,_,h⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i, by simpa using (sum_le_sum (s := univ) h)⟩

theorem center (T : I → J → ℝ) :
    ∑ i, sq (fun j => (Fintype.card I : ℝ)*T i j - ∑ k, T k j) ≤
      (Fintype.card I : ℝ)^2 * ∑ i, sq (T i) := by
  unfold sq
  rw [sum_comm, sum_comm (f := fun i j => (T i j)^2), mul_sum]
  apply sum_le_sum
  intro j _
  let n := (Fintype.card I : ℝ)
  let a := ∑ k, T k j
  have e (i : I) : (n*T i j-a)^2 = n^2*(T i j)^2 - 2*n*a*T i j + a^2 := by ring
  change ∑ i, (n*T i j-a)^2 ≤ n^2*∑ i, (T i j)^2
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have q : 0 ≤ n*a^2 := by unfold n; positivity
  unfold a n at *
  linarith

theorem centeredStep [Nonempty I] (W : I → J → ℝ) (mean : ∀ j, ∑ i, W i j = 0)
    (v : J → ℝ) :
    ∃ i, (Fintype.card I : ℝ)*sq (fun j => W i j + v j) ≤
      ∑ k, sq (W k) + (Fintype.card I : ℝ)*sq v := by
  obtain ⟨i,h⟩ := choose (fun i => sq (fun j => W i j + v j))
  refine ⟨i,h.trans_eq ?_⟩
  unfold sq
  rw [sum_comm, sum_comm (f := fun i j => (W i j)^2), mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, mean, sum_const, card_univ,
    nsmul_eq_mul,mul_zero,zero_mul,add_zero]

theorem discrepancy [Nonempty I] (T : I → J → ℝ) (m : ℕ) :
    ∃ l : List I, l.length = m ∧
      sq (fun j => (Fintype.card I : ℝ)*draw T l j - m*(∑ i, T i j)) ≤
        m*(Fintype.card I : ℝ)*(∑ i, sq (T i)) := by
  induction m with
  | zero => exact ⟨[], rfl, by simp [draw,sq]⟩
  | succ m ih =>
    obtain ⟨l,hl,e⟩ := ih
    let n := (Fintype.card I : ℝ)
    let W := fun i j => n*T i j - ∑ k, T k j
    have w : ∀ j, ∑ i, W i j = 0 := by
      intro j
      simp [W,sum_sub_distrib,← mul_sum,n]
    obtain ⟨i,hi⟩ := centeredStep W w (fun j => n*draw T l j - m*(∑ k, T k j))
    refine ⟨i::l, by simp [hl], ?_⟩
    rw [Nat.cast_succ]
    have q : 0 < n := by unfold n; positivity
    have iden : (fun j => n*draw T (i::l) j - ((m:ℝ)+1)*(∑ k, T k j)) =
        (fun j => W i j + (n*draw T l j - m*(∑ k, T k j))) := by
      funext j
      simp only [W,draw]
      ring
    apply le_of_mul_le_mul_left _ q
    unfold n at *
    rw [iden]
    unfold W at hi ⊢
    linarith only [hi,center T,mul_le_mul_of_nonneg_left e q.le]

theorem sample [Nonempty I] (T : I → J → ℝ) (m : ℕ) (hm : 0 < m) :
    ∃ l : List I, l.length = m ∧
      (m:ℝ)*sq (fun j => est T l j - ∑ i, T i j) ≤
        (Fintype.card I : ℝ)*(∑ i, sq (T i)) := by
  obtain ⟨l,hl,h⟩ := discrepancy T m
  refine ⟨l,hl,?_⟩
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have r : (m:ℝ)^2*sq (fun j => est T l j - ∑ i, T i j) =
      sq (fun j => (Fintype.card I : ℝ)*draw T l j - m*(∑ i, T i j)) := by
    unfold sq
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold est
    rw [hl, ← mul_pow, mul_sub, mul_div_cancel₀ _ pos.ne']
  apply le_of_mul_le_mul_left _ pos
  linarith only [r,h]

end ShiftSP
