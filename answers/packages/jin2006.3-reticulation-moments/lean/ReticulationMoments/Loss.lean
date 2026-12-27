module

public import ReticulationMoments.Paths

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open scoped Classical

variable [Fintype R] [Fintype I] [DecidableEq R]

lemma gap_expand (m : Model R I X) (μ ν : Law R) :
    countGap m μ ν = (∑ s : Path m, |profileProb m μ (successes m s) -
      profileProb m ν (successes m s)|) / 2 := by
  unfold countGap
  congr 1
  rw [← sum_fiberwise_of_maps_to
    (s := univ) (t := univ.image (successes m)) (g := successes m)
    (fun s h => mem_image_of_mem (successes m) h)
    (fun s => |profileProb m μ (successes m s) - profileProb m ν (successes m s)|)]
  refine sum_congr rfl fun a _ => ?_
  simp only [countMass,← mul_sub,abs_mul,Nat.abs_cast]
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

theorem count_bound [∀ i, Fintype (X i)] (m : Model R I X) (normal : normalized m)
    (μ ν : Law R) :
    tv (observedLaw m μ) (observedLaw m ν) ≤ countGap m μ ν := by
  let d := fun s => profileProb m μ (successes m s) - profileProb m ν (successes m s)
  have bound (x : ∀ i, X i) :
      |observedLaw m μ x - observedLaw m ν x| ≤ ∑ s, kernel m s x * |d s| := by
    rw [data_mixture,data_mixture,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro s _
    have h : 0 ≤ kernel m s x := prod_nonneg fun i _ => (normal i _).1 _
    rw [← mul_sub,abs_mul,abs_of_nonneg h]
  rw [gap_expand,tv]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (sum_le_sum fun x _ => bound x).trans ?_
  rw [sum_comm]
  simp only [← sum_mul,sum_kernel m normal,one_mul,d]
  exact le_rfl

omit [Fintype R] [Fintype I] in
lemma reveal_normal (m : Model R I X) : normalized (reveal m) := by
  intro i s
  constructor
  · intro x
    change (0:ℝ) ≤ if x = _ then 1 else 0
    split <;> norm_num
  simp [reveal]

lemma direct (m : Model R I X) (μ : Law R) (x : Path m) :
    observedLaw (reveal m) μ x = profileProb m μ (successes m x) := by
  have h (s : Path m) : kernel (reveal m) s x = if x = s then 1 else 0 := by
    change (∏ i, if x i = s i then (1:ℝ) else 0) = _
    rw [Fintype.prod_boole]
    simp [funext_iff]
  rw [data_mixture]
  change (∑ s : Path m, kernel (reveal m) s x * profileProb m μ (successes m s)) = _
  simp [h]

theorem count_attained (m : Model R I X) (μ ν : Law R) :
    normalized (reveal m) ∧
      tv (observedLaw (reveal m) μ) (observedLaw (reveal m) ν) = countGap m μ ν := by
  refine ⟨reveal_normal m, ?_⟩
  rw [gap_expand,tv]
  simp_rw [direct]

end

end ReticulationMoments.Proof
