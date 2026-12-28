module

public import QuintetIdeals.Clear

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial

def atOne : Observed →+* Observed := eval₂Hom C ![a,1,c,d,f,k]

lemma atOne_eq_zero (p : Observed) : atOne p = 0 ↔ s ∣ p := by
  constructor
  · intro hp
    have hx (j : Fin 6) : Cleared (RingHom.id _) atOne 1 s (X j) := by
      by_cases h : j = 1
      · subst j
        exact ⟨0,1,by simp [atOne],by simp [s,b]⟩
      apply cleared_eq
      fin_cases j <;> simp_all [atOne,a,c,d,f,k]
    obtain ⟨n,v,hv,hl⟩ := clear_all (RingHom.id _) atOne 1 s
      (by intro z; simp [atOne]) hx p
    simp [hp] at hv
    simpa [hv] using hl
  rintro ⟨w,rfl⟩
  simp [s,b,atOne]

lemma s_ne : s ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ : Fin 6 => (0 : ℂ))) h
  simp [s,b] at this

lemma prime_s : Prime s := by
  apply (Ideal.span_singleton_prime s_ne).mp
  have he : Ideal.span {s} = RingHom.ker atOne := by
    ext p
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, atOne_eq_zero]
  rw [he]
  exact RingHom.ker_isPrime atOne

def testPoint : Fin 6 → ℂ := ![1,1,2,3,4,5]

def slope (N : Observed) : ℂ := eval testPoint (pderiv 1 N)

private lemma simple (N : Observed) (hn : atOne N = 0) (hd : slope N ≠ 0) :
    ∃ F, s*F = N ∧ ¬ s ∣ F := by
  obtain ⟨F, hf⟩ := (atOne_eq_zero N).mp hn
  refine ⟨F,hf.symm,?_⟩
  rintro ⟨g,rfl⟩
  apply hd
  have he : eval testPoint s = 0 := by simp [testPoint,s,b]
  simp [hf,slope,Derivation.leibniz,he]

lemma factor0 : ∃ F, s*F = numerator0 ∧ ¬ s ∣ F := by
  apply simple
  · simp [atOne,numerator0,numeratorR,numeratorT,numeratorCubic,s,a,b,c,d,f]
    ring
  have hh : slope numerator0 = 24 := by
    norm_num [slope,numerator0,numeratorR,numeratorT,numeratorCubic,s,a,b,c,d,f,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, testPoint]
  rw [hh]
  norm_num

lemma factor4 : ∃ F, s*F = numerator4 ∧ ¬ s ∣ F := by
  apply simple
  · simp [atOne,numerator4,numeratorSmall,numeratorR,numeratorT,numeratorCubic,s,a,b,c,d,f,k]
    ring
  have hh : slope numerator4 = 128 := by
    have h2 : pderiv (1 : Fin 6) (2 : Observed) = 0 := by
      simpa using (pderiv (1 : Fin 6) (R := ℂ)).map_natCast 2
    have h3 : pderiv (1 : Fin 6) (3 : Observed) = 0 := by
      simpa using (pderiv (1 : Fin 6) (R := ℂ)).map_natCast 3
    norm_num [h2,h3,slope,numerator4,numeratorSmall,numeratorR,numeratorT,numeratorCubic,s,a,b,c,d,f,k,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, testPoint]
  rw [hh]
  norm_num

lemma factor5 : ∃ F, s*F = numerator5 ∧ ¬ s ∣ F := by
  apply simple
  · simp [atOne,numerator5,s,a,b,d,f,k]
  have hh : slope numerator5 = 16 := by
    norm_num [slope,numerator5,s,a,b,d,f,k,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, testPoint]
  rw [hh]
  norm_num

end QuintetIdeals
