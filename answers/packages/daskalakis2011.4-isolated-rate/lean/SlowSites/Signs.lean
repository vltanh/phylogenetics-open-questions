module
public import SlowSites.Vote
@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

theorem binaryFactors {Ω P : Type} [Fintype Ω] (μ : Law Ω) (S : Finset P)
    (X : P → Ω → ℝ) (sign : ∀ i x, |X i x| = 1)
    (moments : ∀ T ⊆ S, mean μ (fun x => ∏ i ∈ T, X i x) = ∏ i ∈ T, mean μ (X i)) :
    factors μ S X := by
  intro f
  let a := fun i => (f i 1 - f i (-1))/2
  let b := fun i => (f i 1 + f i (-1))/2
  have eq (i : P) (x : Ω) : f i (X i x) = a i * X i x + b i := by
    unfold a b
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (sign i x) with h|h <;> rw [h] <;> ring
  simp_rw [eq,lin]
  simp only [mean,Finset.prod_add,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  have e := moments T (mem_powerset.mp hT)
  unfold mean at e
  simp only [← mul_sum,prod_mul_distrib]
  rw [← e, mul_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  ring

theorem pathPanel {I Ω P E : Type} [Fintype Ω] (D : Layout P) (μ : Law Ω)
    (r : I → ℝ) (edge : E → ℝ) (path : P → Finset E) (Z : I → E → Ω → ℝ)
    (lengths : ∀ p, D.d p = ∑ e ∈ path p, edge e)
    (avoid : ∀ x y, ¬D.meets x y → Disjoint (path x) (path y))
    (one : ∀ i e w, |Z i e w| = 1)
    (ind : ∀ i T, mean μ (fun w => ∏ e ∈ T, Z i e w) =
       ∏ e ∈ T, exp (-(r i * edge e))) :
    Panel D μ r (fun i x w => ∏ e ∈ path x, Z i e w) := by
  have sign (i : I) (x : P) (w : Ω) : |∏ e ∈ path x, Z i e w| = 1 := by
    rw [abs_prod]
    simp [one]
  have est (i : I) (x : P) :
      mean μ (fun w => ∏ e ∈ path x, Z i e w) = exp (-(r i * D.d x)) := by
    rw [ind,lengths,mul_sum,← sum_neg_distrib,exp_sum]
  constructor
  · intro S h i
    apply binaryFactors μ S _ (sign i)
    intro T t
    have dis : Set.PairwiseDisjoint (↑T) path := by
      intro x hx y hy ne
      exact avoid _ _ (h.disjoint x (t hx) y (t hy) ne)
    simp_rw [← prod_biUnion dis,ind]
    rw [prod_biUnion dis]
  · exact est
  intro i x w
  rw [← est]
  have b : |mean μ (fun v => ∏ e ∈ path x, Z i e v)| ≤ 1 := by
    have hi := mono μ (X := fun v => ∏ e ∈ path x, Z i e v) (Y := fun _ => 1)
      (fun v => (le_abs_self _).trans (sign i x v).le)
    have lo := mono μ (X := fun _ => -1) (Y := fun v => ∏ e ∈ path x, Z i e v)
      (fun v => (abs_le.mp (sign i x v).le).1)
    rw [const] at lo hi
    exact abs_le.mpr ⟨lo,hi⟩
  exact (abs_sub _ _).trans (by linarith [sign i x w])

end SlowSites
