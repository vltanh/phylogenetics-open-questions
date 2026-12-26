module
public import WindowPooling.Channels

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma labels_total (θ ρ : ℝ) : ∑ g, ∑ h, labels θ ρ g h = 1 := by
  norm_num [labels,response,Fin.sum_univ_three]
  ring

lemma separate_marginal (θ ρ r : ℝ) (i : Vote) :
    ∑ j, separateLaw θ ρ r i j = response (θ*r) 0 i := by
  have hsum (h : Vote) : ∑ j, response r h j = 1 := by
    fin_cases h <;> norm_num [Fin.sum_univ_three,response] <;> ring
  unfold separateLaw
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset Vote)) (t := (univ : Finset Vote))
    (f := fun j h => labels θ ρ _ h * response r _ i * response r h j)]
  simp only [← mul_sum,hsum,mul_one]
  fin_cases i <;> norm_num [Fin.sum_univ_three,labels,response] <;> ring

lemma star_joint (ρ r : ℝ) (i j : Vote) :
    separateLaw 0 ρ r i j = (1-ρ*r^2)/9 + if i = j then ρ*r^2/3 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [separateLaw,labels,response,Fin.sum_univ_three] <;> ring

lemma star_variance (ρ r : ℝ) (v : Vote → ℝ) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j, separateLaw 0 ρ r i j * (v i + v j)^2) =
    2*(1+ρ*r^2)/3 * ∑ i, v i ^ 2 := by
  simp only [Fin.sum_univ_three] at hv
  have h : v 2 = -(v 0 + v 1) := by linarith
  norm_num [Fin.sum_univ_three,star_joint,h]
  ring

lemma pooled_expansion (θ ρ r z : ℝ) (i : Vote) :
    poolLaw θ ρ r z i =
    response (θ*(copySlope ρ r z + (r-copySlope ρ r z)*θ)) 0 i := by
  fin_cases i <;>
    norm_num [poolLaw,labels,response,bothCall,copySlope,Fin.sum_univ_three] <;> ring

lemma pooled_independent (θ r z : ℝ) :
    poolLaw θ 0 r z 0 =
    pooledProbability ((1+2*r)/3) ((1-r)/3) z ((1+2*θ)/3) ((1-θ)/3) ((1-θ)/3) := by
  rw [pooled_expansion]
  simp [response,copySlope,pooledProbability]
  ring

lemma exact_gap (θ ρ r z : ℝ) :
    poolLaw θ ρ r z 0 - poolLaw θ ρ r z 1 =
    θ*(copySlope ρ r z + (r-copySlope ρ r z)*θ) := by
  rw [pooled_expansion,pooled_expansion]
  norm_num [response]
  ring

lemma copy_local_factor (F : ℝ → ℝ) (h ρ a b c : ℝ) (hF : StrictMono F)
    (hh : 0 < h) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    F (Real.sqrt 6 * h * a / Real.sqrt (1+ρ*a^2)) <
      F (Real.sqrt 3 * h * ((1-ρ)*b+ρ*c)) ↔ 0 < advantage ρ a b c := by
  have hρ' := hρ.1
  have h1 : 0 ≤ 1-ρ := sub_nonneg.mpr hρ.2
  rw [hF.lt_iff_lt,div_lt_iff₀ (by positivity)]
  have hx : 0 ≤ Real.sqrt 6*h*a := by positivity
  have hy : 0 ≤ Real.sqrt 3*h*((1-ρ)*b+ρ*c)*Real.sqrt (1+ρ*a^2) := by positivity
  rw [← sq_lt_sq₀ hx hy]
  simp only [mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num),
    Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sq_sqrt (show 0 ≤ 1+ρ*a^2 by positivity)]
  rw [← sub_pos,show 3*h^2*((1-ρ)*b+ρ*c)^2*(1+ρ*a^2)-6*h^2*a^2 =
    3*h^2*advantage ρ a b c by unfold advantage; ring]
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < 3*h^2))

end WindowPoolingProof
