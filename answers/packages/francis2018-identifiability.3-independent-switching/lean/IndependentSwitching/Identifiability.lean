import IndependentSwitching.Words

noncomputable section
open scoped BigOperators
open Matrix

namespace IndependentSwitching

variable {S T A W : Type*} [Fintype S] [Fintype T]
  [DecidableEq S] [DecidableEq T]

/-- Equality of bilinear forms on generators extends to every finitely supported combination. -/
theorem bilinear_combinations_eq
    (f : W → S → ℝ) (g : W → T → ℝ)
    (B : (S → ℝ) →ₗ[ℝ] (S → ℝ) →ₗ[ℝ] ℝ)
    (C : (T → ℝ) →ₗ[ℝ] (T → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ u v, B (f u) (f v) = C (g u) (g v)) (c d : W →₀ ℝ) :
    B (Finsupp.linearCombination ℝ f c) (Finsupp.linearCombination ℝ f d) =
    C (Finsupp.linearCombination ℝ g c) (Finsupp.linearCombination ℝ g d) := by
  classical
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, h]

@[simp] theorem diagonalMap_single_one (E : S → A → ℝ) (a : A) (i : S) :
    diagonalMap E a (Pi.single i 1) = E i a • Pi.single i (1 : ℝ) := by
  funext j
  rw [diagonalMap, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_apply, h, Ne.symm h]

/-- Transferring a coordinate indicator through equal observable moments gives a nonzero
simultaneous eigenvector in the other hidden-state space. -/
theorem transfer_eigenvector
    (f : W → S → ℝ) (g : W → T → ℝ)
    (E : S → A → ℝ) (F : T → A → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hg : Submodule.span ℝ (Set.range g) = ⊤)
    (hG : ∀ u v, gramForm c₁ (f u) (f v) = gramForm c₂ (g u) (g v))
    (hD : ∀ a u v, symbolForm c₁ E a (f u) (f v) =
      symbolForm c₂ F a (g u) (g v))
    (i : S) (c : W →₀ ℝ)
    (hc : Finsupp.linearCombination ℝ f c = Pi.single i 1) :
    let z := Finsupp.linearCombination ℝ g c
    z ≠ 0 ∧ ∀ a, diagonalMap F a z = E i a • z := by
  classical
  let z := Finsupp.linearCombination ℝ g c
  have hnorm := bilinear_combinations_eq f g (gramForm c₁) (gramForm c₂) hG c c
  have hz : z ≠ 0 := by
    intro hz
    have hz' : Finsupp.linearCombination ℝ g c = 0 := hz
    have hbad : c₁ = 0 := by simpa [hc, hz'] using hnorm
    exact (ne_of_gt hc₁) hbad
  refine ⟨hz, ?_⟩
  intro a
  apply sub_eq_zero.mp
  apply zero_of_dot_features g hg
  intro w
  have hGc := bilinear_combinations_eq f g (gramForm c₁) (gramForm c₂)
    hG c (Finsupp.single w 1)
  have hDc := bilinear_combinations_eq f g (symbolForm c₁ E a) (symbolForm c₂ F a)
    (hD a) c (Finsupp.single w 1)
  have hG' : c₁ * f w i = c₂ * (z ⬝ᵥ g w) := by
    simpa [hc, z] using hGc
  have hD' : c₁ * (E i a * f w i) =
      c₂ * (diagonalMap F a z ⬝ᵥ g w) := by
    simpa [hc, z, smul_dotProduct] using hDc
  have hzero : c₂ * ((diagonalMap F a z - E i a • z) ⬝ᵥ g w) = 0 := by
    rw [sub_dotProduct, smul_dotProduct]
    change c₂ * ((diagonalMap F a z ⬝ᵥ g w) - E i a * (z ⬝ᵥ g w)) = 0
    calc
      c₂ * ((diagonalMap F a z ⬝ᵥ g w) - E i a * (z ⬝ᵥ g w)) =
          c₂ * (diagonalMap F a z ⬝ᵥ g w) - E i a * (c₂ * (z ⬝ᵥ g w)) := by ring
      _ = c₁ * (E i a * f w i) - E i a * (c₁ * f w i) := by rw [← hD', ← hG']
      _ = 0 := by ring
  exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hc₂)

/-- The diagonal spectrum is intrinsic to the observable Gram and symbol forms. -/
theorem frame_emission_inclusion
    (f : W → S → ℝ) (g : W → T → ℝ)
    (E : S → A → ℝ) (F : T → A → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : Submodule.span ℝ (Set.range f) = ⊤)
    (hg : Submodule.span ℝ (Set.range g) = ⊤)
    (hG : ∀ u v, gramForm c₁ (f u) (f v) = gramForm c₂ (g u) (g v))
    (hD : ∀ a u v, symbolForm c₁ E a (f u) (f v) =
      symbolForm c₂ F a (g u) (g v)) :
    ∀ i, ∃ j, E i = F j := by
  classical
  intro i
  obtain ⟨c, hc⟩ :=
    (span_range_eq_top_iff_surjective_finsuppLinearCombination ℝ (v := f)).mp hf (Pi.single i 1)
  obtain ⟨hz, heig⟩ := transfer_eigenvector f g E F c₁ c₂ hc₁ hc₂ hg hG hD i c hc
  let z := Finsupp.linearCombination ℝ g c
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    apply hz
    funext j
    exact not_not.mp ((not_exists.mp h) j)
  refine ⟨j, ?_⟩
  funext a
  have ha : F j a * z j = E i a * z j := by
    simpa only [diagonalMap, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul] using congrFun (heig a) j
  exact (mul_right_cancel₀ hj ha).symm

/-- Distinct state emissions turn the intrinsic spectrum into a bijection of states.
The state-space cardinalities are not assumed equal. -/
theorem frame_emissions_equiv
    (f : W → S → ℝ) (g : W → T → ℝ)
    (E : S → A → ℝ) (F : T → A → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : Submodule.span ℝ (Set.range f) = ⊤)
    (hg : Submodule.span ℝ (Set.range g) = ⊤)
    (hE : Function.Injective E) (hF : Function.Injective F)
    (hG : ∀ u v, gramForm c₁ (f u) (f v) = gramForm c₂ (g u) (g v))
    (hD : ∀ a u v, symbolForm c₁ E a (f u) (f v) =
      symbolForm c₂ F a (g u) (g v)) :
    ∃ e : S ≃ T, ∀ i, E i = F (e i) := by
  classical
  choose φ hφ using frame_emission_inclusion f g E F c₁ c₂ hc₁ hc₂ hf hg hG hD
  have hinj : Function.Injective φ := by
    intro i j hij
    apply hE
    rw [hφ i, hφ j, hij]
  have hsurj : Function.Surjective φ := by
    intro j
    obtain ⟨i, hi⟩ := frame_emission_inclusion g f F E c₂ c₁ hc₂ hc₁ hg hf
      (fun u v => (hG u v).symm) (fun a u v => (hD a u v).symm) j
    refine ⟨i, hF ?_⟩
    exact (hφ i).symm.trans hi.symm
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

/-- Full finite-word laws determine a finite symmetric HMM, up to a hidden-state
permutation, whenever its transition is nonsingular and its emissions are distinct.
Neither a common state count nor ergodicity is assumed. -/
theorem hmm_identifiable [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  classical
  obtain ⟨hG, hD, hP⟩ := sameWordLaw_moments M N hLaw
  have hFM := feature_span_top M hPM hEM
  have hFN := feature_span_top N hPN hEN
  obtain ⟨e, he⟩ := frame_emissions_equiv (feature M) (feature N) M.emission N.emission
    (uniformWeight S) (uniformWeight T) uniformWeight_pos uniformWeight_pos
    hFM hFN hEM hEN hG hD
  have hw : uniformWeight S = uniformWeight T := by
    unfold uniformWeight
    rw [Fintype.card_congr e]
  have hsurj :=
    (span_range_eq_top_iff_surjective_finsuppLinearCombination ℝ (v := feature M)).mp hFM
  choose coeff hcoeff using fun i : S => hsurj (Pi.single i 1)
  have transported (i : S) :
      Finsupp.linearCombination ℝ (feature N) (coeff i) = Pi.single (e i) 1 := by
    let z := Finsupp.linearCombination ℝ (feature N) (coeff i)
    obtain ⟨_, heig⟩ := transfer_eigenvector (feature M) (feature N) M.emission N.emission
      (uniformWeight S) (uniformWeight T) uniformWeight_pos uniformWeight_pos
      hFN hG hD i (coeff i) (hcoeff i)
    have hzero (j : T) (hj : j ≠ e i) : z j = 0 := by
      by_contra hz
      apply hj
      apply hEN
      funext a
      have ha : N.emission j a * z j = M.emission i a * z j := by
        simpa only [diagonalMap_apply, Pi.smul_apply, smul_eq_mul] using congrFun (heig a) j
      exact (mul_right_cancel₀ hz ha).trans (congrFun (he i) a)
    have hsum : (∑ j : T, z j) = z (e i) := by
      exact Finset.sum_eq_single (e i) (fun j _ hj => hzero j hj) (by simp)
    have hGram := bilinear_combinations_eq (feature M) (feature N)
      (gramForm (uniformWeight S)) (gramForm (uniformWeight T)) hG
      (coeff i) (Finsupp.single [] 1)
    have hvalue : uniformWeight S = uniformWeight T * z (e i) := by
      have hvalue₀ : uniformWeight S = uniformWeight T * (z ⬝ᵥ (1 : T → ℝ)) := by
        simpa [hcoeff i] using hGram
      simpa only [dotProduct_one, hsum] using hvalue₀
    have hone : z (e i) = 1 := by
      rw [← hw] at hvalue
      apply mul_left_cancel₀ (ne_of_gt (uniformWeight_pos (S := S)))
      simpa using hvalue.symm
    funext j
    by_cases hj : j = e i
    · subst j
      simpa using hone
    · rw [Pi.single_eq_of_ne hj]
      exact hzero j hj
  refine ⟨e, fun i a => congrFun (he i) a, ?_⟩
  intro i j
  have htrans := bilinear_combinations_eq (feature M) (feature N)
    (transitionForm (uniformWeight S) M.transition)
    (transitionForm (uniformWeight T) N.transition) hP (coeff j) (coeff i)
  have hvalue : uniformWeight S * M.transition i j =
      uniformWeight T * N.transition (e i) (e j) := by
    simpa [hcoeff, transported, Matrix.mulVec_single_one] using htrans
  rw [← hw] at hvalue
  exact mul_left_cancel₀ (ne_of_gt (uniformWeight_pos (S := S))) hvalue

theorem state_count_identifiable [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    Fintype.card S = Fintype.card T := by
  obtain ⟨e, _, _⟩ := hmm_identifiable M N hPM hPN hEM hEN hLaw
  exact Fintype.card_congr e

/-- Failure of state isomorphism is witnessed by an actual finite observed word.
This does not assert a target-sized block bound against arbitrarily larger models. -/
theorem finite_word_witness [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N)
    (hne : ¬ ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j))) :
    ∃ w, wordProbability M w ≠ wordProbability N w := by
  classical
  by_contra h
  apply hne
  apply hmm_identifiable M N hPM hPN hEM hEN
  intro w
  exact not_not.mp ((not_exists.mp h) w)

end IndependentSwitching
