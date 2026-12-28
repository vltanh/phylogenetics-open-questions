module

public import ReticulationMoments.Rules

public import ReticulationMoments.Channel

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open scoped Classical

variable [Fintype R] [Fintype I] [DecidableEq R]

def kernel (m : Model R I X) (s : Path m) (x : ∀ i, X i) :=
  ∏ i, m.emission i (x i) (flip m i (s i))

lemma path_factor (m : Model R I X) (s : Path m) (g : Point R) :
    ∏ i, chance m i (s i) g = trial m (successes m s) g := by
  let f := fun i r => if picked m s r i then (g r:ℝ) else 1-(g r:ℝ)
  have h (i : I) : chance m i (s i) g = ∏ r, if r ∈ m.scope i then f i r else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_subtype _ (fun _ => Iff.rfl)]
    apply prod_congr rfl
    intro r _
    simp [f,picked,r.property,bernoulli]
  simp_rw [h]
  rw [prod_comm]
  unfold trial
  apply prod_congr rfl
  intro r _
  let u := univ.filter (fun i => r ∈ m.scope i)
  have eq : u.filter (picked m s r) = univ.filter (picked m s r) := by
    ext i
    simp only [u,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    exact fun h => h.choose
  have ca : (u.filter (picked m s r)).card = successes m s r := by
    rw [eq,successes]
    congr 1
    ext i
    simp [picked]
  have d : u.card = degree m r := rfl
  have co : (u.filter (fun i => ¬ picked m s r i)).card = degree m r - successes m s r := by
    have := card_filter_add_card_filter_not (s := u) (picked m s r)
    omega
  rw [← prod_filter]
  change ∏ i ∈ u, (if picked m s r i then (g r:ℝ) else 1 - (g r:ℝ)) = _
  rw [prod_ite,prod_const,prod_const,ca,co]

lemma path_expansion (m : Model R I X) (x : ∀ i, X i) (g : Point R) :
    observation m x g =
      ∑ s : Path m, kernel m s x * trial m (successes m s) g := by
  simp_rw [observation,emit]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib,path_factor]
  rfl

lemma data_mixture (m : Model R I X) (μ : Law R) (x : ∀ i, X i) :
    observedLaw m μ x = ∑ s : Path m, kernel m s x * profileProb m μ (successes m s) := by
  change expect μ (observation m x) = _
  rw [funext (path_expansion m x)]
  apply expect_rule μ (fun s => kernel m s x) (fun s => trial m (successes m s))
  intro s
  unfold trial
  fun_prop

omit [Fintype R] [DecidableEq R] in
lemma sum_kernel [∀ i, Fintype (X i)] (m : Model R I X) (normal : normalized m)
    (s : Path m) : (∑ x, kernel m s x) = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (fun i x => m.emission i x (flip m i (s i)))]
  exact prod_eq_one fun i _ => (normal i _).2

end

end ReticulationMoments.Proof
