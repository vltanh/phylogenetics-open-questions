module

public import SpectralRecovery.Witness

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence MeasureTheory

variable {E F : Type*} [Fintype E] [Fintype F]

theorem onset_visible (P : E → ExpEdge) (hP : ∀ i, (P i).Valid)
    (s : ℝ) (h : Onset P s) : ∃ r, spectrum P r s ≠ 0 := by
  obtain ⟨i,hi⟩ := h.2
  have hd (j : E) : (P j).death ≠ some s :=
    fun he => ((hP j).2.2 s he).not_ge (h.1 j)
  refine ⟨(P i).rate,ne_of_gt ?_⟩
  apply Finset.sum_pos'
  · intro j _
    simp only [ExpEdge.jump,ite_eq_right (hd j),sub_zero]
    split_ifs <;> first | exact (hP j).2.1.le | exact le_rfl
  exact ⟨i,Finset.mem_univ _,by simpa [ExpEdge.jump,hi,hd i] using (hP i).2.1⟩

theorem onset_lower (P : E → ExpEdge) (hP : ∀ i, (P i).Valid)
    (s : ℝ) (h : Onset P s) {r t : ℝ} (ht : spectrum P r t ≠ 0) : s ≤ t := by
  by_contra! hl
  apply ht
  apply Finset.sum_eq_zero
  intro i _
  have hb := hl.trans_le (h.1 i)
  have hd : (P i).death ≠ some t := fun he => hb.asymm ((hP i).2.2 t he)
  simp [ExpEdge.jump,hb.ne',hd]

theorem arbitrary_mask_profiles (P : E → ExpEdge) (Q : F → ExpEdge)
    (hP : ∀ i, (P i).Valid) (hQ : ∀ j, (Q j).Valid)
    (hp : ∀ i, 0 ≤ (P i).birth) (hq : ∀ j, 0 ≤ (Q j).birth)
    (ν : ℝ) (hν : 0 < ν) (L B : ℕ) (hB : 8*B*B ≤ L+1)
    (hE : Fintype.card E ≤ B) (hF : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = L →
      maskLaw (profileDensity P) ν w = maskLaw (profileDensity Q) ν w) :
    spectrum P = spectrum Q := by
  have h := finite_profile_laplace_extension B ν (flatten P) (flatten Q) hν
    (by rwa [flatten_length]) (by rwa [flatten_length])
    (by
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact (hP i).1)
    (by
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact (hQ i).1)
    (fun k hk => same_profile_samples P Q hP hQ hp hq hν hz k (by omega))
  funext r t
  exact spectrum_determined P Q hP hQ (all_samples_profile P Q hP hQ hp hq hν h) r t

/-- `cor:exterior` A finite linked law identifies the first age of a cross-pair component. -/
theorem first_contact (P : E → ExpEdge) (Q : F → ExpEdge)
    (hP : ∀ i, (P i).Valid) (hQ : ∀ j, (Q j).Valid)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h₁ : Onset P s) (h₂ : Onset Q t)
    (ν : ℝ) (hν : 0 < ν) (L B : ℕ) (hB : 8*B*B ≤ L+1)
    (hE : Fintype.card E ≤ B) (hF : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = L →
      maskLaw (profileDensity P) ν w = maskLaw (profileDensity Q) ν w) :
    s = t := by
  have he := arbitrary_mask_profiles P Q hP hQ (fun i => hs.trans (h₁.1 i))
    (fun j => ht.trans (h₂.1 j)) ν hν L B hB hE hF hz
  obtain ⟨a,ha⟩ := onset_visible P hP s h₁
  obtain ⟨b,hb⟩ := onset_visible Q hQ t h₂
  rw [he] at ha
  rw [← he] at hb
  exact le_antisymm (onset_lower P hP s h₁ hb) (onset_lower Q hQ t h₂ ha)

theorem component_integral (κ p b : ℝ) (d : Option ℝ)
    (h : (component κ p b d).Valid) :
    (∫ t, (component κ p b d).coeff t * Real.exp (-κ*t)) =
      p - d.elim 0 (fun u => p * Real.exp (-κ*(u-b))) := by
  have hp : 0 < κ := h.1
  have he := edge_power_integral _ h (show (0:ℝ) < 1 by norm_num) 0
  rw [edge_sample_integral_formula _ _ one_pos h.1] at he
  simp only [pow_zero,mul_one] at he
  change (∫ t, (component κ p b d).coeff t * Real.exp (-κ*t)) =
    edgeLaplaceIntegralFormula 1 (component κ p b d) 0 at he
  rw [he]
  have aux (x : ℝ) : κ*p*Real.exp (κ*b) / κ * Real.exp (-κ*x) =
    p * Real.exp (-κ*(x-b)) := Hybrid.boundary_mass_from_amplitude _ _ _ _ hp.ne'
  cases d <;> simp only [component,edgeLaplaceIntegralFormula, Nat.cast_zero, mul_zero,
    add_zero,Option.elim,mul_sub,aux,sub_self,Real.exp_zero,mul_one]

/-- `cor:exterior` The exterior pairs in the binary funnel example have positive normalized profiles with onset at the corresponding attachment. -/
theorem cross_profile (p s m r k a b : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hm : s < m) (hr : m < r) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    (∀ i, (crossProfile p s m r k a b i).Valid) ∧
    Onset (crossProfile p s m r k a b) s ∧
    (∫ t, profileDensity (crossProfile p s m r k a b) t) = 1 := by
  have hv : ∀ i, (crossProfile p s m r k a b i).Valid := by
    intro i
    have hz : 0 < 1-p := sub_pos.mpr hp'
    fin_cases i <;> simp [ExpEdge.Valid,crossProfile,component,hk,ha,hb,hm,hr]
      <;> positivity
  refine ⟨hv,⟨?_,⟨0,rfl⟩⟩,?_⟩
  · intro i
    fin_cases i <;> simp [crossProfile,component,hm.le,(hm.trans hr).le]
  unfold profileDensity
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero,add_zero]
    change (∫ t, (component k p s (some m)).coeff t * Real.exp (-k*t)) +
      ((∫ t, (component a (p*Real.exp (-k*(m-s))) m (some r)).coeff t * Real.exp (-a*t)) +
       (∫ t, (component b (1-p+p*Real.exp (-k*(m-s))*Real.exp (-a*(r-m))) r none).coeff t *
         Real.exp (-b*t))) = 1
    rw [component_integral _ _ _ _ (hv 0),component_integral _ _ _ _ (hv 1),
      component_integral _ _ _ _ (hv 2)]
    simp only [Option.elim]
    ring
  simpa using edge_power_integrable _ (hv i) (show (0:ℝ) < 1 by norm_num) 0

end
end SpectralRecovery
