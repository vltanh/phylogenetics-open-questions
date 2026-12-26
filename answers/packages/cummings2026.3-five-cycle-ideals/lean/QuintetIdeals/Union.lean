module

public import QuintetIdeals.Rows

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


private lemma separate04 : ¬ numerator0 ∣ shared4 := by
  rintro ⟨p,hp⟩
  have := congrArg (eval (![3,2,-1,4,-1,3] : Fin 6 → ℂ)) hp
  norm_num [shared4,numerator0,numeratorSmall,numeratorR,numeratorT,numeratorCubic,s,a,b,c,d,f,k] at this

private lemma separate05 : ¬ numerator0 ∣ shared5 := by
  rintro ⟨p,hp⟩
  have := congrArg (eval (![3,2,-1,4,-1,3] : Fin 6 → ℂ)) hp
  norm_num [shared5,numerator0,numeratorSmall,numeratorR,numeratorT,numeratorCubic,s,a,b,c,d,f,k] at this

private lemma separate45 : ¬ shared4 ∣ shared5 := by
  rintro ⟨p,hp⟩
  have := congrArg (eval (![1,2,1,2,1,14] : Fin 6 → ℂ)) hp
  norm_num [shared5,shared4,numeratorSmall,numeratorR,numeratorT,numeratorCubic,s,a,b,c,d,f,k] at this

private lemma single (m : Observed →+* Parameters) (num F : Observed)
    (hm : isFullReducedIdeal m num) (h : s * F = num) :
    RingHom.ker m = Ideal.span {F} ∧ Prime F := by
  obtain ⟨G,hG,_,hi,hker⟩ := hm
  have : G = F := mul_left_cancel₀ s_ne (hG.trans h.symm)
  subst G
  refine ⟨hker,(Ideal.span_singleton_prime hi.ne_zero).mp ?_⟩
  rw [← hker]
  exact RingHom.ker_isPrime _

private lemma reduced_intersection (F G H : Observed)
    (hF : s * F = numerator0) (hG : s * G = shared4) (hH : s * H = shared5) :
    RingHom.ker model0 ⊓ RingHom.ker common4 ⊓ RingHom.ker common5 =
      Ideal.span {F * G * H} := by
  obtain ⟨h₀,p₀⟩ := single _ _ _ pendant_root_reduced_kernel hF
  obtain ⟨h₄,p₄⟩ := single _ _ _ shared4_kernel hG
  obtain ⟨h₅,_⟩ := single _ _ _ shared5_kernel hH
  have h04 : ¬ F ∣ G := by
    intro h
    apply separate04
    rw [← hF,← hG]
    exact mul_dvd_mul_left _ h
  have h05 : ¬ F ∣ H := by
    intro h
    apply separate05
    rw [← hF,← hH]
    exact mul_dvd_mul_left _ h
  have h45 : ¬ G ∣ H := by
    intro h
    apply separate45
    rw [← hG,← hH]
    exact mul_dvd_mul_left _ h
  rw [h₀,h₄,h₅]
  ext p
  simp only [Ideal.mem_inf,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,q,rfl⟩
    have hq : G ∣ q := (p₄.dvd_or_dvd h₂).resolve_left h45
    obtain ⟨r,rfl⟩ := hq
    have hr : F ∣ r := (p₀.dvd_or_dvd ((p₀.dvd_or_dvd h₁).resolve_left h05)).resolve_left h04
    obtain ⟨u,rfl⟩ := hr
    exact ⟨u,by ring⟩
  rintro ⟨q,rfl⟩
  exact ⟨⟨⟨G*H*q,by ring⟩,⟨F*H*q,by ring⟩⟩,⟨F*G*q,by ring⟩⟩

/-- Full vanishing ideal of the union of the roots B, AB and BC. -/
theorem root_union (F G H : Observed)
    (hF : s * F = numerator0) (hG : s * G = shared4) (hH : s * H = shared5) :
    RingHom.ker (model0.comp graph04) ⊓ RingHom.ker (common4.comp graph04) ⊓
      RingHom.ker (common5.comp graph04) = graphSpan graph04 (F * G * H) := by
  change Ideal.comap graph04 (RingHom.ker model0) ⊓ Ideal.comap graph04 (RingHom.ker common4) ⊓
    Ideal.comap graph04 (RingHom.ker common5) = _
  rw [← Ideal.comap_inf,← Ideal.comap_inf,reduced_intersection F G H hF hG hH]
  exact graph_span _ _ _ _

end QuintetIdeals
