module

public import WeightedSoftwired.Extreme

@[expose] public section

namespace WeightedSoftwired

variable {A E : Type*} [Fintype A] [DecidableEq A] [DecidableEq E]

theorem path_congruence (T : Display A E) {θ η : E → ℝ}
    (h : ∀ e ∈ arcs T, θ e = η e) : conditional θ T = conditional η T := by
  induction T with
  | blank => funext x; rfl
  | tip => funext x; rfl
  | attach t P u it iu =>
    have ht : ∀ e ∈ arcs t, θ e = η e := fun e he =>
      h e (by simp [arcs,he])
    have hu : ∀ e ∈ arcs u, θ e = η e := fun e he =>
      h e (by simp [arcs,he])
    have he : (∏ e ∈ P, θ e) = ∏ e ∈ P, η e :=
      Finset.prod_congr rfl (fun e he => h e (by simp [arcs,he]))
    funext s
    rw [conditional, conditional, he, it ht, iu hu]

theorem splice_rates (T U : Display A E) (P : Finset E)
    (hemb : embedded (.attach T P U))
    {θ η : E → ℝ} (hθ : validRates θ) (hη : validRates η) (b : Bool) :
    ∃ ξ : E → ℝ, validRates ξ ∧ conditional ξ T = conditional θ T ∧
      conditional ξ U = conditional η U ∧ (∏ e ∈ P, ξ e) = (if b then 1 else 0) := by
  obtain ⟨_,_,hne,hpt,hpu,htu⟩ := hemb
  let ξ := fun e => if e ∈ P then (if b then (1 : ℝ) else 0)
                        else if e ∈ arcs T then θ e else η e
  refine ⟨ξ, ?_, path_congruence T ?_, path_congruence U ?_, ?_⟩
  · intro e
    dsimp [ξ]
    split_ifs <;> simp [hθ e,hη e]
  · intro e he
    have hn := Finset.disjoint_left.mp hpt.symm he
    simp [ξ, hn, he]
  · intro e he
    have hn := Finset.disjoint_left.mp hpu.symm he
    have ht := Finset.disjoint_left.mp htu.symm he
    simp [ξ, hn, ht]
  · cases b with
    | false =>
      obtain ⟨e,he⟩ := hne
      exact Finset.prod_eq_zero he (by simp [ξ, he])
    | true => exact Finset.prod_eq_one (fun e he => by simp [ξ, he])

variable [Nontrivial A]

omit [DecidableEq E] [DecidableEq A] [Nontrivial A] in
theorem average_at_state (f : A → ℝ) (h : ∀ x, 0 ≤ f x) (t : A) :
    f t * unitMass A ≤ average f := by
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun s _ => h s)
    (Finset.mem_univ t)) (unit_nonneg A)

theorem assignment_lower (T : Display A E) (hemb : embedded T) (s : A) (n : ℕ)
    (h : feasible T s n) :
    ∃ θ : E → ℝ, validRates θ ∧ unitMass A ^ n ≤ conditional θ T s := by
  induction T generalizing s n with
  | blank =>
    refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    exact pow_le_one₀ (unit_nonneg A) (unit_le A)
  | tip a =>
    have ha : s = a := h
    refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    simpa only [conditional, ha, ite_true] using
      pow_le_one₀ (unit_nonneg A) (unit_le A) (n := n)
  | attach T P U it iu =>
    obtain ⟨k,j,t,ht,hu,hcost⟩ := h
    obtain ⟨θ,hθ,hk⟩ := it hemb.1 s k ht
    obtain ⟨η,hη,hj⟩ := iu hemb.2.1 t j hu
    obtain ⟨ξ,hξ,leq,req,peq⟩ :=
      splice_rates T U P hemb hθ hη (decide (s = t))
    refine ⟨ξ,hξ,?_⟩
    apply (pow_le_pow_of_le_one (unit_nonneg A) (unit_le A) hcost).trans
    rw [conditional, leq, req, peq, Nat.add_assoc, pow_add]
    apply mul_le_mul hk _ (pow_nonneg (unit_nonneg A) _) (conditional_nonneg hθ T s)
    by_cases hst : s = t
    · subst t
      simpa [branch,delta] using hj
    · have hm := (mul_le_mul_of_nonneg_right hj (unit_nonneg A)).trans
        (average_at_state _ (conditional_nonneg hη U) t)
      simpa [hst, branch, delta, pow_succ] using hm

/-- A single network assignment attains the unrestricted profile for the chosen embedding. -/
theorem tree_profile (T : Display A E) (hemb : embedded T) (hobs : observed T)
    (p : ℕ) (hp : pars T p) :
    (∀ θ, validRates θ → probability T θ ≤ 1 / alphabet A ^ (p+1)) ∧
      ∃ θ, validRates θ ∧ probability T θ = 1 / alphabet A ^ (p+1) := by
  refine ⟨profile_upper T hobs p hp, ?_⟩
  obtain ⟨s,hs⟩ := hp.1
  obtain ⟨θ,hθ,h⟩ := assignment_lower T hemb s p hs
  refine ⟨θ,hθ, le_antisymm (profile_upper T hobs p hp θ hθ) ?_⟩
  have hm := (mul_le_mul_of_nonneg_right h (unit_nonneg A)).trans
    (average_at_state _ (conditional_nonneg hθ T) s)
  rw [← pow_succ] at hm
  simpa only [unitMass, inv_pow, one_div, probability] using hm

end WeightedSoftwired
