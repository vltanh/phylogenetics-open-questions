import WeightedSmall.Moments

namespace WeightedSmall
open scoped BigOperators

theorem dirac_stochastic {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : α → σ) : StochasticRows (fun x => dirac (f x)) := by
  constructor
  · intro x s; simp only [dirac]; split_ifs <;> norm_num
  · intro x; simp [dirac]

theorem update_stochastic {α σ : Type*} [Fintype σ] [DecidableEq α]
    [DecidableEq σ] {d : α → σ → ℝ} (hd : StochasticRows d) (x : α) (s : σ) :
    StochasticRows (Function.update d x (dirac s)) := by
  constructor
  · intro y t
    by_cases h : y=x
    · subst y
      simp only [Function.update_self,dirac]
      split_ifs <;> norm_num
    · simpa [Function.update_of_ne h] using hd.1 y t
  · intro y
    by_cases h : y=x
    · subst y; simp [dirac]
    · simpa [Function.update_of_ne h] using hd.2 y

theorem local_update_average {α σ : Type*} [Fintype σ] [DecidableEq α]
    [DecidableEq σ] (K : σ → σ → σ → ℝ) (r : Triplet α)
    (d : α → σ → ℝ) (hd : StochasticRows d) (x : α) :
    (∑ s, d x s * localMean K (Function.update d x (dirac s)) r) =
      localMean K d r := by
  classical
  by_cases hl : r.left=x
  · subst x
    have hr : r.right ≠ r.left := r.left_ne_right.symm
    have ho : r.out ≠ r.left := r.left_ne_out.symm
    simp [localMean,Function.update_of_ne hr,Function.update_of_ne ho,dirac,
      Finset.mul_sum,mul_assoc]
  by_cases hr : r.right=x
  · subst x
    have ho : r.out ≠ r.right := r.right_ne_out.symm
    unfold localMean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Function.update_of_ne hl, Function.update_of_ne ho, Function.update_self, dirac]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  by_cases ho : r.out=x
  · subst x
    simp only [localMean,Function.update_of_ne hl,Function.update_of_ne hr,
      Function.update_self,dirac]
    simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  · simp only [localMean,Function.update_of_ne hl,Function.update_of_ne hr,
      Function.update_of_ne ho]
    rw [← Finset.sum_mul,hd.2 x,one_mul]

theorem potential_update_average {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq α] [DecidableEq σ] (K : σ → σ → σ → ℝ)
    (rows : ι → Triplet α) (w : ι → ℝ) (d : α → σ → ℝ)
    (hd : StochasticRows d) (x : α) :
    (∑ s, d x s * potential K rows w (Function.update d x (dirac s))) =
      potential K rows w d := by
  unfold potential
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ s, d x s * (w i *
      localMean K (Function.update d x (dirac s)) (rows i)) =
      w i * (d x s * localMean K (Function.update d x (dirac s)) (rows i)) by
        intro s; ring]
  rw [← Finset.mul_sum,local_update_average K (rows i) d hd x]

theorem weighted_average_le_max {σ : Type*} [Fintype σ] [Nonempty σ]
    (p v : σ → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s,p s=1) :
    ∃ s, (∑ t,p t*v t) ≤ v s := by
  classical
  obtain ⟨s,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset σ)
    v Finset.univ_nonempty
  refine ⟨s,?_⟩
  calc
    ∑ t,p t*v t ≤ ∑ t,p t*v s := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hmax t (Finset.mem_univ t)) (hp t)
    _ = v s := by rw [← Finset.sum_mul,hs,one_mul]

theorem coordinate_step {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (d : α → σ → ℝ) (hd : StochasticRows d) (x : α) :
    ∃ s, potential K rows w d ≤
      potential K rows w (Function.update d x (dirac s)) := by
  obtain ⟨s,hs⟩ := weighted_average_le_max (d x)
    (fun s => potential K rows w (Function.update d x (dirac s)))
    (hd.1 x) (hd.2 x)
  rw [potential_update_average K rows w d hd x] at hs
  exact ⟨s,hs⟩

theorem fix_set {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (S : Finset α) (d : α → σ → ℝ) (hd : StochasticRows d) :
    ∃ d', StochasticRows d' ∧ potential K rows w d ≤ potential K rows w d' ∧
      (∀ x ∈ S, ∃ s, d' x = dirac s) ∧ (∀ x ∉ S, d' x=d x) := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty => exact ⟨d,hd,le_rfl,by simp,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨s,hs⟩ := coordinate_step K rows w d hd x
    let e := Function.update d x (dirac s)
    obtain ⟨d',hd',hval,hfixed,houtside⟩ := ih e (update_stochastic hd x s)
    refine ⟨d',hd',hs.trans hval,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨s,by rw [houtside y hx]; simp [e]⟩
      · exact hfixed y hy
    · intro y hy
      have hyS : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
      have hyx : y ≠ x := fun h => hy (by simp [h])
      rw [houtside y hyS]
      simp [e,hyx]

theorem dirac_potential {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq σ] (K : σ → σ → σ → ℝ) (rows : ι → Triplet α)
    (w : ι → ℝ) (f : α → σ) :
    potential K rows w (fun x => dirac (f x)) = score K rows w f := by
  simp [potential,localMean,score,dirac]

theorem weighted_completion {α σ ι : Type*} [Fintype α] [Fintype σ]
    [Fintype ι] [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (p : σ → ℝ) (hp : ∀ s,0 ≤ p s) (hs : ∑ s,p s=1) :
    ∃ f : α → σ, mean p K * (∑ i,w i) ≤ score K rows w f := by
  classical
  have hd : StochasticRows (fun _ : α => p) := ⟨fun _ => hp,fun _ => hs⟩
  obtain ⟨d',hd',hval,hfixed,_⟩ := fix_set K rows w Finset.univ
    (fun _ : α => p) hd
  choose f hf using fun x => hfixed x (Finset.mem_univ x)
  have heq : d' = fun x => dirac (f x) := funext hf
  rw [heq,dirac_potential] at hval
  refine ⟨f,?_⟩
  convert hval using 1
  simp only [potential,localMean,mean,← Finset.sum_mul]
  ring

theorem even_weighted_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (h : ℕ) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ f : α → EvenSlot h,
      evenRatio h * (∑ i,w i) ≤ score evenKernel rows w f := by
  have hp := optimal_even_stochastic h
  obtain ⟨f,hf⟩ := weighted_completion evenKernel rows w (optimalEvenMass h)
    hp.1 hp.2
  rw [optimal_even_moment] at hf
  exact ⟨f,hf⟩

theorem odd_weighted_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (k : ℕ) (hk : 0 < k)
    (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ f : α → Fin k, oddRatio k * (∑ i,w i) ≤
      score (fun a b c : Fin k => baseKernel a.val b.val c.val) rows w f := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hs : (∑ _ : Fin k,(1 : ℝ)/k)=1 := by
    simp [hk.ne']
  obtain ⟨f,hf⟩ := weighted_completion
    (fun a b c : Fin k => baseKernel a.val b.val c.val) rows w
    (fun _ => (1 : ℝ)/k) (fun _ => by positivity) hs
  rw [odd_moment hk] at hf
  exact ⟨f,hf⟩

end WeightedSmall
