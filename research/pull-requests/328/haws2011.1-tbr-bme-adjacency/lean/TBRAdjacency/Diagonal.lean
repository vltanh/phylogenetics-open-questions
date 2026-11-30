import TBRAdjacency.Gluing

namespace TBRAdjacency

variable {A B : Type*} [Fintype A] [Fintype B]

theorem correlation_glue (u : Component A) (v : Component B)
    (hu : Normalized u) (hv : Normalized v) (a b c d : ℝ) (i : A) (j : B) :
    correlation a b c d i j (glue u v) =
      scalarScore a b c d (profile u i) (profile v j) := by
  simp [correlation, LinearMap.comp_apply, leftProj_glue u v hv,
    rightProj_glue u v hu, glue, scalarScore, profile]

/-- Lemma 4.1(a): the chosen diagonal has equal scores. -/
theorem scalar_diagonal (a b c d : ℝ) :
    scalarScore a b c d a c = scalarScore a b c d b d := by
  unfold scalarScore
  ring

/-- Lemma 4.1(b): the exact positive gap to either opposite reconnection. -/
theorem scalar_gaps (a b c d : ℝ) :
    scalarScore a b c d a c - scalarScore a b c d a d =
        2*(a-b)^2*(c-d)^2 ∧
    scalarScore a b c d a c - scalarScore a b c d b c =
        2*(a-b)^2*(c-d)^2 := by
  constructor <;> unfold scalarScore <;> ring

theorem scalar_off_strict (a b c d : ℝ) (hab : a ≠ b) (hcd : c ≠ d) :
    scalarScore a b c d a d < scalarScore a b c d a c ∧
    scalarScore a b c d b c < scalarScore a b c d a c := by
  have hp : 0 < 2*(a-b)^2*(c-d)^2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hcd))
  obtain ⟨h₁,h₂⟩ := scalar_gaps a b c d
  constructor <;> linarith

/-- Theorem 4.2: every finite four-reconnection face with two changing
attachment profiles has an exposed diagonal. This is the new geometric step. -/
theorem diagonal_exposure {I : Type*} [Fintype I]
    (w : I → Joined A B)
    (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁)
    (f : Joined A B →ₗ[ℝ] ℝ) (m : ℝ)
    (hf : Exposes w f m (fun t => Four u₀ u₁ v₀ v₁ (w t)))
    (i : A) (j : B) (hp : profile u₀ i ≠ profile u₁ i)
    (hq : profile v₀ j ≠ profile v₁ j) :
    ∃ F : Joined A B →ₗ[ℝ] ℝ, ∃ M : ℝ,
      Exposes w F M (fun t => Diagonal u₀ u₁ v₀ v₁ (w t)) := by
  let a := profile u₀ i
  let b := profile u₁ i
  let c := profile v₀ j
  let d := profile v₁ j
  let g := correlation a b c d i j
  let h := scalarScore a b c d a c
  have h00 : g (glue u₀ v₀) = h := correlation_glue _ _ hu₀ hv₀ _ _ _ _ _ _
  have h01 : g (glue u₀ v₁) < h := by
    rw [correlation_glue u₀ v₁ hu₀ hv₁]
    exact (scalar_off_strict a b c d hp hq).1
  have h10 : g (glue u₁ v₀) < h := by
    rw [correlation_glue u₁ v₀ hu₁ hv₀]
    exact (scalar_off_strict a b c d hp hq).2
  have h11 : g (glue u₁ v₁) = h := by
    rw [correlation_glue u₁ v₁ hu₁ hv₁]
    exact (scalar_diagonal a b c d).symm
  have hg (t : I) (ht : Four u₀ u₁ v₀ v₁ (w t)) : g (w t) ≤ h := by
    rcases ht with ht | ht | ht | ht <;> rw [ht]
    · exact le_of_eq h00
    · exact le_of_lt h01
    · exact le_of_lt h10
    · exact le_of_eq h11
  have heq (t : I) (ht : Four u₀ u₁ v₀ v₁ (w t)) :
      g (w t) = h ↔ Diagonal u₀ u₁ v₀ v₁ (w t) := by
    constructor
    · intro hh
      rcases ht with ht | ht | ht | ht
      · exact Or.inl ht
      · rw [ht] at hh
        exact False.elim ((ne_of_lt h01) hh)
      · rw [ht] at hh
        exact False.elim ((ne_of_lt h10) hh)
      · exact Or.inr ht
    · rintro (ht | ht) <;> rw [ht]
      · exact h00
      · exact h11
  obtain ⟨K, _, hK⟩ := refine_exposure w f g m h
    (fun t => Four u₀ u₁ v₀ v₁ (w t))
    (fun t => Diagonal u₀ u₁ v₀ v₁ (w t)) hf hg heq
  refine ⟨K • f + g, K*m+h, hK.1, ?_⟩
  intro t
  rw [hK.2 t]
  constructor
  · exact And.right
  · intro hd
    refine ⟨?_, hd⟩
    rcases hd with hd | hd
    · exact Or.inl hd
    · exact Or.inr (Or.inr (Or.inr hd))

/-- Lemma 4.3: the two marginals and one mixed moment give affine
independence of the four reconnections when both profile coordinates differ. -/
theorem four_moment_independence (a b c d r₀₀ r₀₁ r₁₀ r₁₁ : ℝ)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hs : r₀₀+r₀₁+r₁₀+r₁₁ = 0)
    (hp : (r₀₀+r₀₁)*a + (r₁₀+r₁₁)*b = 0)
    (hq : (r₀₀+r₁₀)*c + (r₀₁+r₁₁)*d = 0)
    (hm : r₀₀*a*c + r₀₁*a*d + r₁₀*b*c + r₁₁*b*d = 0) :
    r₀₀ = 0 ∧ r₀₁ = 0 ∧ r₁₀ = 0 ∧ r₁₁ = 0 := by
  have hm' : r₁₁ * ((a-b)*(c-d)) = 0 := by
    linear_combination hm - c*hp - a*hq + a*c*hs
  have h11 : r₁₁ = 0 :=
    (mul_eq_zero.mp hm').resolve_right (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd))
  have hp' : r₁₀*(a-b) = 0 := by
    rw [h11] at hp hs
    linear_combination a*hs - hp
  have h10 : r₁₀ = 0 := (mul_eq_zero.mp hp').resolve_right (sub_ne_zero.mpr hab)
  have hq' : r₀₁*(c-d) = 0 := by
    rw [h11] at hq hs
    linear_combination c*hs - hq
  have h01 : r₀₁ = 0 := (mul_eq_zero.mp hq').resolve_right (sub_ne_zero.mpr hcd)
  exact ⟨by linarith, h01, h10, h11⟩

/-- Lemma 4.4: a constant attachment profile gives the exact parallelogram
identity, so the changing-profile condition cannot be removed. -/
theorem flat_parallelogram (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (h : (∀ a, profile u₀ a = profile u₁ a) ∨
      (∀ b, profile v₀ b = profile v₁ b)) :
    glue u₀ v₀ + glue u₁ v₁ = glue u₀ v₁ + glue u₁ v₀ := by
  ext c
  rcases c with aa | (bb | ⟨a,b⟩)
  · simp [glue]
  · simp [glue, add_comm]
  · change profile u₀ a * profile v₀ b + profile u₁ a * profile v₁ b =
      profile u₀ a * profile v₁ b + profile u₁ a * profile v₀ b
    rcases h with h | h
    · rw [h a]
      ring
    · rw [h b]
      ring

/-- Lemma 4.5: if opposite vertices satisfy a parallelogram identity, a
supporting objective tying one diagonal must tie the other two vertices. -/
theorem parallelogram_tie {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀₀ x₀₁ x₁₀ x₁₁ : E) (f : E →ₗ[ℝ] ℝ) (m : ℝ)
    (hp : x₀₀+x₁₁ = x₀₁+x₁₀)
    (h00 : f x₀₀ = m) (h11 : f x₁₁ = m)
    (h01 : f x₀₁ ≤ m) (h10 : f x₁₀ ≤ m) :
    f x₀₁ = m ∧ f x₁₀ = m := by
  have h := congrArg f hp
  simp only [map_add] at h
  constructor <;> linarith

end TBRAdjacency
