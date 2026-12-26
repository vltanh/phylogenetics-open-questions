module
public import SlowSites.Law
@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

variable {Ω I : Type} [Fintype Ω]

lemma positiveMean (μ : Law Ω) (Y : Ω → ℝ) (h : ∀ x, 0 ≤ Y x) : 0 ≤ mean μ Y :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (h x)

lemma mgf (μ : Law Ω) (S : Finset I) (X : I → Ω → ℝ) (a : I → ℝ) (θ : ℝ)
    (ind : factors μ S X) (avg : ∀ i ∈ S, mean μ (X i) = a i)
    (low : ∀ i ∈ S, ∀ x, |X i x - a i| ≤ 2) (t : |θ| ≤ 1/2) :
    mean μ (fun x => exp (θ * ((∑ i ∈ S, X i x) - ∑ i ∈ S, a i))) ≤
      exp (S.card * (4*θ^2)) := by
  have eq (x : Ω) : exp (θ * ((∑ i ∈ S, X i x) - ∑ i ∈ S, a i)) =
      ∏ i ∈ S, exp (θ*(X i x - a i)) := by
    rw [← sum_sub_distrib,mul_sum,Real.exp_sum]
  simp_rw [eq]
  rw [ind (fun i z => exp (θ * (z - a i)))]
  rw [Real.exp_natCast_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => positiveMean μ _ fun _ => (exp_pos _).le)
    (fun i hi => moment μ _ _ _ (avg i hi) (low i hi) t)

theorem concentration {Ω I : Type} [Fintype Ω] (μ : Law Ω) (S : Finset I)
    (X : I → Ω → ℝ) (a : I → ℝ) (t : ℝ)
    (ind : factors μ S X) (avg : ∀ i ∈ S, mean μ (X i) = a i)
    (low : ∀ i ∈ S, ∀ x, |X i x - a i| ≤ 2) (pos : 0 < t) (sm : t ≤ 1) :
    risk μ (fun x => S.card * t < |(∑ i ∈ S, X i x) - ∑ i ∈ S, a i|) ≤ tail S.card t := by
  let Z := fun x => (∑ i ∈ S, X i x) - ∑ i ∈ S, a i
  let c := (S.card:ℝ) * t^2/8
  have one (s : ℝ) (hs : s = t/8 ∨ s = -(t/8)) :
      risk μ (fun x => c ≤ s * Z x) ≤ exp (-(S.card:ℝ)*t^2/16) := by
    have st : |s| ≤ 1/2 := by rw [abs_le]; rcases hs with rfl|rfl <;> constructor <;> linarith
    have h := mgf μ S X a s ind avg low st
    have r := markov μ (fun x => c ≤ s * Z x) _ c _ (fun _ => (exp_pos _).le)
      (fun _ e => exp_le_exp.mpr e) h
    apply r.trans
    apply exp_le_exp.mpr
    dsimp [c]
    rcases hs with rfl|rfl <;> exact le_of_eq (by ring)
  unfold tail
  rw [two_mul]
  refine le_trans (SlowSites.union μ _ _ _ ?_) (add_le_add
    (one _ (Or.inl rfl)) (one _ (Or.inr rfl)))
  intro x hx
  change (S.card:ℝ)*t < |Z x| at hx
  rcases lt_abs.mp hx with e|e
  · exact Or.inl (by unfold c; nlinarith [mul_lt_mul_of_pos_left e pos])
  exact Or.inr (by unfold c; nlinarith [mul_lt_mul_of_pos_left e pos])

end SlowSites
