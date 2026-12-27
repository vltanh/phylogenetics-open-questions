module
public import GuideSP.Mean
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {p : I → ℝ}

lemma twice (hp : Law p) (f : I → ℝ) :
    pairs p (fun i j => if i = j then 0 else f i + f j) =
      2 * avg p (fun i => (1-p i)*f i) := by
  have split (i j : I) : (if i = j then 0 else f i + f j) =
      f i + f j - (if i = j then 2*f i else 0) := by
    split_ifs with h
    · rw [h]; ring
    ring
  have diag (i : I) : avg p (fun j => if i = j then 2*f i else 0) = p i*(2*f i) := by
    simp [avg, mul_ite]
  simp only [pairs,split,sub_avg,add_avg,avg_const hp,diag]
  simp only [avg,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem spokes (p : I → ℝ) (hp : Law p) (d C : I → I → ℝ) (c : I)
    (diag : ∀ i, C i i = 0) (via : ∀ i j, C i j ≤ d c i + d c j) :
    pairs p C ≤ star p d c := by
  unfold star
  rw [← twice hp (d c)]
  apply pairs_le hp
  intro i j
  split_ifs with h
  · simp [h,diag]
  exact via i j

theorem blend (p : I → ℝ) (d : I → I → ℝ) (sym : ∀ i j, d i j = d j i) :
    avg p (fun i => (1+p i) * star p d i) =
      2 * (pairs p d - correction p d) := by
  let f := fun i j => (1+p i)*((1-p j)*d i j)
  have h : avg p (fun i => (1+p i) * star p d i) = 2 * pairs p f := by
    simp only [star,f,pairs,mul_avg]
    rw [← mul_avg]
    apply congrArg (avg p)
    funext i
    ring
  rw [h,two_mul (pairs p f)]
  have E : pairs p (fun i j => f j i) = pairs p f := avg_swap _
  have z : pairs p f + pairs p (fun i j => f j i) =
      2*(pairs p d - correction p d) := by
    simp only [pairs,correction,avg,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold f
    rw [sym j i]
    ring
  linarith

theorem frequency (p : I → ℝ) (hp : Law p) (d : I → I → ℝ)
    (sym : ∀ i j, d i j = d j i) (out : ℝ) (best : ∀ i, out ≤ star p d i) :
    (1+massSq p)*out ≤ 2*(pairs p d - correction p d) := by
  rw [← blend p d sym]
  have h : (1+massSq p)*out = avg p (fun i => (1+p i)*out) := by
    unfold massSq avg
    rw [show (1:ℝ) = ∑ i, p i from hp.mass.symm,← sum_add_distrib,sum_mul]
    exact sum_congr rfl (fun i _ => by rw [hp.mass];ring)
  rw [h]
  exact avg_mono hp fun i => mul_le_mul_of_nonneg_left (best i) (by linarith [hp.nonneg i])

theorem original (p : I → ℝ) (hp : Law p) (d : I → I → ℝ)
    (sym : ∀ i j, d i j = d j i) (nonneg : ∀ i j, 0 ≤ d i j)
    (out : ℝ) (best : ∀ i, out ≤ star p d i) :
    out ≤ (2-massSq p)*pairs p d := by
  have corr : 0 ≤ correction p d := pairs_bound hp fun i j =>
    mul_nonneg (mul_nonneg (hp.nonneg i) (hp.nonneg j)) (nonneg i j)
  have s : 0 ≤ massSq p := sum_nonneg fun _ _ => sq_nonneg _
  have w : 0 ≤ pairs p d := pairs_bound hp nonneg
  apply le_of_mul_le_mul_left _ (show 0 < 1+massSq p by linarith)
  nlinarith [frequency p hp d sym out best,
    mul_nonneg (mul_nonneg s (sub_nonneg.mpr (mass_le hp))) w]

end GuideSP
