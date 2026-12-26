module

public import QuintetIdeals.CommonDefs
public import QuintetIdeals.Graph

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


private lemma shear_inverse (q r u v : ℂ) (h : u + q*v = 0) (hv : r*v = 1) :
    (changeRow u v).comp (changeRow q r) = RingHom.id Observed := by
  have hc : (C u + C q * C v : Observed) = 0 := by
    rw [← map_mul,← map_add,h,map_zero]
  have hd : (C r * C v : Observed) = 1 := by rw [← map_mul,hv,map_one]
  apply ringHom_ext
  · intro z
    simp [changeRow]
  intro j
  fin_cases j <;> simp [changeRow,a,b,c,d,f,k,← mul_assoc,hd]
  · linear_combination -(X (5 : Fin 6) : Observed) * hc
  · linear_combination (X (5 : Fin 6) : Observed) * hc
  · linear_combination -(X (5 : Fin 6) : Observed) * hc
  · linear_combination (X (5 : Fin 6) : Observed) * hc

private lemma change_kernel (m : Observed →+* Parameters) (num : Observed)
    (q r u v : ℂ) (h : u + q*v = 0) (hv : r*v = 1) (hq : q + u*r = 0)
    (hm : isFullReducedIdeal m num) :
    isFullReducedIdeal (m.comp (changeRow u v)) (changeRow q r num) := by
  let α := changeRow q r
  let β := changeRow u v
  have ha (p : Observed) : β (α p) = p := DFunLike.congr_fun (shear_inverse q r u v h hv) p
  have hb (p : Observed) : α (β p) = p := DFunLike.congr_fun
    (shear_inverse u v q r hq ((mul_comm _ _).trans hv)) p
  have hf (q r : ℂ) : changeRow q r s = s := by simp [s,b,changeRow]
  let equiv : Observed ≃+* Observed :=
    { α with invFun := β, left_inv := ha, right_inv := hb }
  obtain ⟨F,hF,hdiv,hirr,hker⟩ := hm
  refine ⟨α F,by rw [← hF,map_mul,hf],?_,Irreducible.map equiv hirr,?_⟩
  · intro h'
    have := map_dvd β h'
    rw [ha,show β s = s from hf _ _] at this
    exact hdiv this
  ext p
  change β p ∈ RingHom.ker m ↔ _
  rw [hker, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · intro hp
    simpa only [hb] using map_dvd α hp
  intro hp
  simpa only [ha] using map_dvd β hp


private lemma row_eq (q r : ℂ) :
    changeRow q r numeratorSmall = numeratorSmall ∧
    changeRow q r numeratorCubic = numeratorCubic - C q * k * s ∧
    changeRow q r numeratorT = numeratorT ∧
    changeRow q r numeratorR = numeratorR := by
  simp [changeRow,numeratorSmall,numeratorCubic,s,numeratorT,numeratorR,a,b,c,d,f,k]
  repeat' apply And.intro
  all_goals ring

lemma shared4_pull : changeRow (2/5) (3/5) numerator4 = shared4 := by
  obtain ⟨hy,hn,ht,hr⟩ := row_eq (2/5) (3/5)
  have hs (q r : ℂ) : changeRow q r s = s := by simp [changeRow,s,b]
  have hb (q r : ℂ) : changeRow q r b = b := by simp [changeRow,b]
  have hk (q r : ℂ) : changeRow q r k = C r * k := by simp [changeRow,k]
  have hc : (3*C ((3:ℂ)/5)-2*C ((2:ℂ)/5) : Observed) = 1 := by
    simpa only [map_sub,map_mul,map_ofNat,map_one] using
      congrArg (C : ℂ →+* Observed) (show (3:ℂ)*(3/5)-2*(2/5)=1 by norm_num)
  simp only [numerator4,shared4,map_sub,map_mul,map_add,map_ofNat,map_pow,hy,hn,ht,hr,hs,hb,hk]
  linear_combination (k*s*numeratorT^6) * hc

lemma shared5_pull : changeRow 1 1 numerator5 = shared5 := by
  simp [changeRow,shared5,numerator5,numeratorR,numeratorCubic,numeratorSmall,s,a,b,d,f,k]
  ring

lemma shared4_kernel : isFullReducedIdeal common4 shared4 := by
  rw [← shared4_pull]
  exact change_kernel _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    hybrid_arc_root_reduced_kernel

lemma shared5_kernel : isFullReducedIdeal common5 shared5 := by
  rw [← shared5_pull]
  exact change_kernel _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    next_arc_root_reduced_kernel


theorem common_incoming : isFullIdeal common4 shared4 graph04 := by
  exact graph_kernel _ _ _ _ _ shared4_kernel

theorem common_next : isFullIdeal common5 shared5 graph04 := by
  exact graph_kernel _ _ _ _ _ shared5_kernel

/-- Polynomial syzygy on the whole reduced space, including b=1. -/
theorem shared_syzygy (F₀ F₄ F₅ : Observed)
    (h₀ : s * F₀ = numerator0) (h₄ : s * F₄ = shared4) (h₅ : s * F₅ = shared5) :
    syzygyCoefficient * F₀ + numeratorR^3 * F₄ + numeratorT^6 * F₅ = 0 := by
  apply mul_left_cancel₀ s_ne
  rw [mul_add,mul_add,mul_left_comm _ syzygyCoefficient,mul_left_comm _ (numeratorR^3),
    mul_left_comm _ (numeratorT^6),h₀,h₄,h₅,mul_zero]
  unfold syzygyCoefficient numerator0 shared4 shared5
  ring

end QuintetIdeals
