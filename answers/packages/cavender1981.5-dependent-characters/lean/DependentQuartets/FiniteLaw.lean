module
public import DependentQuartets.Defs
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators
namespace Law

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

def point (a : α) : Law α where
  mass x := if x = a then 1 else 0
  nonneg x := by split <;> norm_num
  normalized := by
    classical
    simp

def map (P : Law α) (g : α → β) : Law β where
  mass y := ∑ x, if g x = y then P.mass x else 0
  nonneg y := Finset.sum_nonneg (fun x _ => by split <;> simp [P.nonneg])
  normalized := by
    classical
    rw [Finset.sum_comm]
    simpa using P.normalized

theorem sum_map (P : Law α) (g : α → β) (f : β → ℝ) :
    (∑ y, (P.map g).mass y*f y) = ∑ x, P.mass x*f (g x) := by
  classical
  simp only [map,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [ite_mul,zero_mul]
  simp

def bind (P : Law α) (K : α → Law β) : Law β where
  mass y := ∑ x, P.mass x*(K x).mass y
  nonneg y := Finset.sum_nonneg (fun x _ => mul_nonneg (P.nonneg x) ((K x).nonneg y))
  normalized := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,(K _).normalized,mul_one,P.normalized]

theorem sum_bind (P : Law α) (K : α → Law β) (f : β → ℝ) :
    (∑ y, (P.bind K).mass y*f y) = ∑ x, P.mass x*(∑ y, (K x).mass y*f y) := by
  simp only [bind,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def mix (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (P Q : Law α) : Law α where
  mass x := (1-θ)*P.mass x+θ*Q.mass x
  nonneg x := add_nonneg (mul_nonneg (by linarith [hθ.2]) (P.nonneg x))
    (mul_nonneg hθ.1 (Q.nonneg x))
  normalized := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,P.normalized,Q.normalized]; ring

theorem sum_mix (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (P Q : Law α) (f : α → ℝ) :
    (∑ x, (mix θ hθ P Q).mass x*f x) = (1-θ)*(∑ x, P.mass x*f x)+θ*(∑ x, Q.mass x*f x) := by
  simp only [mix,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]

def uniform [Nonempty α] : Law α where
  mass _ := 1/(Fintype.card α:ℝ)
  nonneg _ := by positivity
  normalized := by simp [Fintype.card_ne_zero]

def pi (P : ι → Law α) : Law (ι → α) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (P i).nonneg (x i))
  normalized := by rw [← Fintype.prod_sum]; simp only [(P _).normalized,Finset.prod_const_one]

theorem pi_marginal (P : ι → Law α) (i : ι) (a : α) :
    (∑ x : ι → α, if x i = a then (Law.pi P).mass x else 0) = (P i).mass a := by
  classical
  have point (x : ι → α) :
      (if x i = a then (Law.pi P).mass x else 0) =
        ∏ j, if j = i then (if x j = a then (P j).mass (x j) else 0) else (P j).mass (x j) := by
    by_cases ha : x i = a
    · simp only [ha,ite_true,pi]
      apply Finset.prod_congr rfl
      intro j hj
      by_cases eq : j = i
      · subst j; simp [ha]
      · simp [eq]
    · simp only [ha,ite_false]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [ha]
  simp_rw [point]
  rw [← Fintype.prod_sum (fun (j : ι) (v : α) =>
    if j = i then (if v = a then (P j).mass v else 0) else (P j).mass v)]
  have sums (j : ι) :
      (∑ v : α, if j = i then (if v = a then (P j).mass v else 0) else (P j).mass v) =
        if j = i then (P i).mass a else 1 := by
    by_cases eq : j = i
    · subst j; simp
    · simp [eq,(P j).normalized]
  simp_rw [sums]
  simp

end Law
end DependentQuartets
