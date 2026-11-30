import TBRAdjacency.FiniteExposure

namespace TBRAdjacency

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Lemma 3.1(a): the left marginal recovers the marked component. -/
theorem leftProj_glue (u : Component A) (v : Component B) (hv : Normalized v) :
    leftProj (glue u v) = u := by
  ext c
  cases c with
  | inl aa => rfl
  | inr a =>
    change (∑ b, profile u a * profile v b) = profile u a
    rw [← Finset.mul_sum, hv, mul_one]

/-- Lemma 3.1(b): the right marginal recovers the marked component. -/
theorem rightProj_glue (u : Component A) (v : Component B) (hu : Normalized u) :
    rightProj (glue u v) = v := by
  ext c
  cases c with
  | inl bb => rfl
  | inr b =>
    change (∑ a, profile u a * profile v b) = profile v b
    rw [← Finset.sum_mul, hu, one_mul]

/-- The split cost of any normalized gluing is exactly one. -/
theorem crossSum_glue (u : Component A) (v : Component B)
    (hu : Normalized u) (hv : Normalized v) : crossSum (glue u v) = 1 := by
  simp only [crossSum, LinearMap.sum_apply, LinearMap.proj_apply, glue]
  calc
    (∑ a, ∑ b, profile u a * profile v b) =
        ∑ a, profile u a * (∑ b, profile v b) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
    _ = 1 := by
      rw [hv]
      simpa only [mul_one] using (show ∑ a, profile u a = 1 from hu)

/-- The split-membership premise for the four glued trees follows from the
actual split objective, rather than being an additional assumption. -/
theorem four_in_split {I : Type*} (w : I → Joined A B) (S : I → Prop)
    (splitFace : Exposes w (-crossSum) (-1) S)
    (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁) :
    ∀ t, Four u₀ u₁ v₀ v₁ (w t) → S t := by
  intro t ht
  apply (splitFace.2 t).mp
  rcases ht with ht | ht | ht | ht <;> rw [ht]
  · simp [crossSum_glue u₀ v₀ hu₀ hv₀]
  · simp [crossSum_glue u₀ v₁ hu₀ hv₁]
  · simp [crossSum_glue u₁ v₀ hu₁ hv₀]
  · simp [crossSum_glue u₁ v₁ hu₁ hv₁]

/-- Lemma 3.2: marginal endpoint choices and rank-one factorization identify
exactly the four reconnections. -/
theorem four_iff_marginals (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁)
    (x : Joined A B) (hx : x = glue (leftProj x) (rightProj x)) :
    Four u₀ u₁ v₀ v₁ x ↔
      (leftProj x = u₀ ∨ leftProj x = u₁) ∧
      (rightProj x = v₀ ∨ rightProj x = v₁) := by
  constructor
  · intro h
    rcases h with h | h | h | h <;> subst x
    · exact ⟨Or.inl (leftProj_glue _ _ hv₀), Or.inl (rightProj_glue _ _ hu₀)⟩
    · exact ⟨Or.inl (leftProj_glue _ _ hv₁), Or.inr (rightProj_glue _ _ hu₀)⟩
    · exact ⟨Or.inr (leftProj_glue _ _ hv₀), Or.inl (rightProj_glue _ _ hu₁)⟩
    · exact ⟨Or.inr (leftProj_glue _ _ hv₁), Or.inr (rightProj_glue _ _ hu₁)⟩
  · rintro ⟨hl | hl, hr | hr⟩ <;> rw [hl, hr] at hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inr hx))

/-- Lemma 3.3: lifting two component edge objectives cuts out four trees
inside any finite exposed split face. The inputs are the published split-face
and SPR certificates after linear contraction, not the conclusion. -/
theorem four_exposure {I : Type*} [Fintype I]
    (w : I → Joined A B) (S : I → Prop)
    (f : Joined A B →ₗ[ℝ] ℝ) (c : ℝ) (hf : Exposes w f c S)
    (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁)
    (rankone : ∀ t, S t → w t = glue (leftProj (w t)) (rightProj (w t)))
    (gA : Component A →ₗ[ℝ] ℝ) (gB : Component B →ₗ[ℝ] ℝ) (a b : ℝ)
    (hA : ∀ t, S t → gA (leftProj (w t)) ≤ a ∧
      (gA (leftProj (w t)) = a ↔ leftProj (w t) = u₀ ∨ leftProj (w t) = u₁))
    (hB : ∀ t, S t → gB (rightProj (w t)) ≤ b ∧
      (gB (rightProj (w t)) = b ↔ rightProj (w t) = v₀ ∨ rightProj (w t) = v₁))
    (fourInSplit : ∀ t, Four u₀ u₁ v₀ v₁ (w t) → S t) :
    ∃ F : Joined A B →ₗ[ℝ] ℝ, ∃ m : ℝ,
      Exposes w F m (fun t => Four u₀ u₁ v₀ v₁ (w t)) := by
  let g := gA.comp leftProj + gB.comp rightProj
  have hg (t : I) (ht : S t) : g (w t) ≤ a + b := by
    change gA (leftProj (w t)) + gB (rightProj (w t)) ≤ a + b
    exact add_le_add (hA t ht).1 (hB t ht).1
  have heq (t : I) (ht : S t) : g (w t) = a + b ↔ Four u₀ u₁ v₀ v₁ (w t) := by
    change gA (leftProj (w t)) + gB (rightProj (w t)) = a + b ↔ _
    rw [four_iff_marginals u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁ (w t) (rankone t ht)]
    constructor
    · intro h
      have ha := (hA t ht).1
      have hb := (hB t ht).1
      exact ⟨(hA t ht).2.mp (by linarith), (hB t ht).2.mp (by linarith)⟩
    · rintro ⟨ha, hb⟩
      rw [(hA t ht).2.mpr ha, (hB t ht).2.mpr hb]
  obtain ⟨M, _, hM⟩ := refine_exposure w f g c (a+b) S
    (fun t => Four u₀ u₁ v₀ v₁ (w t)) hf hg heq
  refine ⟨M • f + g, M*c+(a+b), hM.1, ?_⟩
  intro t
  rw [hM.2 t]
  exact ⟨And.right, fun h => ⟨fourInSplit t h, h⟩⟩

end TBRAdjacency
