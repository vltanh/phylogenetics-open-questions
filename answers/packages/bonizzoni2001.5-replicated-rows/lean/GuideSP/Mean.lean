module
public import GuideSP.Defs
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {p : I → ℝ}

lemma avg_mono (hp : Law p) {f g : I → ℝ} (le : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hp.nonneg i)

lemma avg_const (hp : Law p) (v : ℝ) : avg p (fun _ => v) = v := by
  simp [avg,← sum_mul,hp.mass]

lemma add_avg (f g : I → ℝ) : avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma sub_avg (f g : I → ℝ) : avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma mul_avg (v : ℝ) (f : I → ℝ) : avg p (fun i => v * f i) = v * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma avg_bound (hp : Law p) {f : I → ℝ} {v : ℝ} (le : ∀ i, v ≤ f i) :
    v ≤ avg p f := (avg_const hp v).symm.le.trans (avg_mono hp le)

lemma avg_swap (f : I → I → ℝ) : pairs p (fun i j => f j i) = pairs p f := by
  simp only [pairs, avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl (fun _ _ => by ring)

lemma pairs_le (hp : Law p) {f g : I → I → ℝ} (le : ∀ i j, f i j ≤ g i j) :
    pairs p f ≤ pairs p g := avg_mono hp fun i => avg_mono hp (le i)

lemma pairs_bound (hp : Law p) {f : I → I → ℝ} {v : ℝ} (le : ∀ i j, v ≤ f i j) :
    v ≤ pairs p f := avg_bound hp fun i => avg_bound hp (le i)

lemma sum_avg {K : Type} [Fintype K] (x : I → K → ℝ) :
    avg p (fun i => ∑ c, x i c) = ∑ c, avg p (fun i => x i c) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma law_le (hp : Law p) (i : I) : p i ≤ 1 :=
  (single_le_sum (f := p) (fun j _ => hp.nonneg j) (mem_univ i)).trans_eq hp.mass

lemma mass_le (hp : Law p) : massSq p ≤ 1 := by
  apply le_trans _ hp.mass.le
  exact sum_le_sum fun i _ => by nlinarith [hp.nonneg i,law_le hp i]

end GuideSP
