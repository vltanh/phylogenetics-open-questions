import TBRAdjacency.Main

/-! Source-reviewed, uncompiled proofs of the independent Challenge statements.
This module must never import the Challenge, whose definitions occupy the same
namespace in its separate comparator environment. No proof holes occur here.
-/

namespace TBRAdjacencyChallenge

open TBRAdjacency

section FiniteExposure


/-- Lemma 2.1; exact manuscript statement in the formal model. -/
theorem finite_strict_bound {I : Type*} [Fintype I] (r : I → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, r i < M := by
  exact TBRAdjacency.finite_strict_bound r

/-- Lemma 2.2; exact manuscript statement in the formal model. -/
theorem refine_exposure {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (w : I → E) (f g : E →ₗ[ℝ] ℝ) (c d : ℝ) (P Q : I → Prop)
    (hf : Exposes w f c P)
    (hg : ∀ i, P i → g (w i) ≤ d)
    (heq : ∀ i, P i → (g (w i) = d ↔ Q i)) :
    ∃ M : ℝ, 0 < M ∧ Exposes w (M • f + g) (M * c + d) (fun i => P i ∧ Q i) := by
  exact TBRAdjacency.refine_exposure w f g c d P Q hf hg heq

end FiniteExposure

section Gluing

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Lemma 3.1 (left); exact manuscript statement in the formal model. -/
theorem leftProj_glue (u : Component A) (v : Component B) (hv : Normalized v) :
    leftProj (glue u v) = u := by
  exact TBRAdjacency.leftProj_glue u v hv

/-- Lemma 3.1 (right); exact manuscript statement in the formal model. -/
theorem rightProj_glue (u : Component A) (v : Component B) (hu : Normalized u) :
    rightProj (glue u v) = v := by
  exact TBRAdjacency.rightProj_glue u v hu

/-- Lemma 3.1 (cut); exact manuscript statement in the formal model. -/
theorem crossSum_glue (u : Component A) (v : Component B)
    (hu : Normalized u) (hv : Normalized v) : crossSum (glue u v) = 1 := by
  exact TBRAdjacency.crossSum_glue u v hu hv

/-- Lemma 3.3 (split membership); exact manuscript statement in the formal model. -/
theorem four_in_split {I : Type*} (w : I → Joined A B) (S : I → Prop)
    (splitFace : Exposes w (-crossSum) (-1) S)
    (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁) :
    ∀ t, Four u₀ u₁ v₀ v₁ (w t) → S t := by
  exact TBRAdjacency.four_in_split w S splitFace u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁

/-- Lemma 3.2; exact manuscript statement in the formal model. -/
theorem four_iff_marginals (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁)
    (x : Joined A B) (hx : x = glue (leftProj x) (rightProj x)) :
    Four u₀ u₁ v₀ v₁ x ↔
      (leftProj x = u₀ ∨ leftProj x = u₁) ∧
      (rightProj x = v₀ ∨ rightProj x = v₁) := by
  exact TBRAdjacency.four_iff_marginals u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁ x hx

/-- Lemma 3.3; exact manuscript statement in the formal model. -/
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
  exact TBRAdjacency.four_exposure w S f c hf u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁ rankone gA gB a b hA hB fourInSplit

end Gluing

section Diagonal

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Lemma 4.1 (diagonal tie); exact manuscript statement in the formal model. -/
theorem scalar_diagonal (a b c d : ℝ) :
    scalarScore a b c d a c = scalarScore a b c d b d := by
  exact TBRAdjacency.scalar_diagonal a b c d

/-- Lemma 4.1 (exact gaps); exact manuscript statement in the formal model. -/
theorem scalar_gaps (a b c d : ℝ) :
    scalarScore a b c d a c - scalarScore a b c d a d =
        2*(a-b)^2*(c-d)^2 ∧
    scalarScore a b c d a c - scalarScore a b c d b c =
        2*(a-b)^2*(c-d)^2 := by
  exact TBRAdjacency.scalar_gaps a b c d

/-- Lemma 4.1 (strictness); exact manuscript statement in the formal model. -/
theorem scalar_off_strict (a b c d : ℝ) (hab : a ≠ b) (hcd : c ≠ d) :
    scalarScore a b c d a d < scalarScore a b c d a c ∧
    scalarScore a b c d b c < scalarScore a b c d a c := by
  exact TBRAdjacency.scalar_off_strict a b c d hab hcd

/-- Theorem 4.2; exact manuscript statement in the formal model. -/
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
  exact TBRAdjacency.diagonal_exposure w u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁ f m hf i j hp hq

/-- Lemma 4.3; exact manuscript statement in the formal model. -/
theorem four_moment_independence (a b c d r₀₀ r₀₁ r₁₀ r₁₁ : ℝ)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hs : r₀₀+r₀₁+r₁₀+r₁₁ = 0)
    (hp : (r₀₀+r₀₁)*a + (r₁₀+r₁₁)*b = 0)
    (hq : (r₀₀+r₁₀)*c + (r₀₁+r₁₁)*d = 0)
    (hm : r₀₀*a*c + r₀₁*a*d + r₁₀*b*c + r₁₁*b*d = 0) :
    r₀₀ = 0 ∧ r₀₁ = 0 ∧ r₁₀ = 0 ∧ r₁₁ = 0 := by
  exact TBRAdjacency.four_moment_independence a b c d r₀₀ r₀₁ r₁₀ r₁₁ hab hcd hs hp hq hm

/-- Lemma 4.4; exact manuscript statement in the formal model. -/
theorem flat_parallelogram (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (h : (∀ a, profile u₀ a = profile u₁ a) ∨
      (∀ b, profile v₀ b = profile v₁ b)) :
    glue u₀ v₀ + glue u₁ v₁ = glue u₀ v₁ + glue u₁ v₀ := by
  exact TBRAdjacency.flat_parallelogram u₀ u₁ v₀ v₁ h

/-- Lemma 4.5; exact manuscript statement in the formal model. -/
theorem parallelogram_tie {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀₀ x₀₁ x₁₀ x₁₁ : E) (f : E →ₗ[ℝ] ℝ) (m : ℝ)
    (hp : x₀₀+x₁₁ = x₀₁+x₁₀)
    (h00 : f x₀₀ = m) (h11 : f x₁₁ = m)
    (h01 : f x₀₁ ≤ m) (h10 : f x₁₀ ≤ m) :
    f x₀₁ = m ∧ f x₁₀ = m := by
  exact TBRAdjacency.parallelogram_tie x₀₀ x₀₁ x₁₀ x₁₁ f m hp h00 h11 h01 h10

end Diagonal

section Rooting

variable {A : Type*} [DecidableEq A]

/-- Lemma 5.1 (nonnegativity); exact manuscript statement in the formal model. -/
theorem rootProfile_nonneg (t : RTree A) (a : A) : 0 ≤ rootProfile t a := by
  exact TBRAdjacency.rootProfile_nonneg t a

/-- Lemma 5.1 (support); exact manuscript statement in the formal model. -/
theorem rootProfile_pos_iff (t : RTree A) (a : A) :
    0 < rootProfile t a ↔ a ∈ leafset t := by
  exact TBRAdjacency.rootProfile_pos_iff t a

/-- Lemma 5.1 (normalization); exact manuscript statement in the formal model. -/
theorem rootProfile_sum [Fintype A] (t : RTree A) : ∑ a, rootProfile t a = 1 := by
  exact TBRAdjacency.rootProfile_sum t

/-- Lemma 5.1 (positive coordinate); exact manuscript statement in the formal model. -/
theorem exists_positive_profile (t : RTree A) : ∃ a, 0 < rootProfile t a := by
  exact TBRAdjacency.exists_positive_profile t

/-- Lemma 5.2; exact manuscript statement in the formal model. -/
theorem reroot_profile_formula (l r : RTree A) (ss : List (RTree A)) (a : A)
    (hr : rootProfile r a = 0) (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (oldRoot l ss r) a = rootProfile l a / 2 ∧
    rootProfile (newRoot l ss r) a =
      (rootProfile l a / 2) * (1/2:ℝ)^ss.length := by
  exact TBRAdjacency.reroot_profile_formula l r ss a hr hs

/-- Theorem 5.3; exact manuscript statement in the formal model. -/
theorem reroot_profile_strict (l r : RTree A) (ss : List (RTree A)) (a : A)
    (hss : ss ≠ []) (hl : 0 < rootProfile l a)
    (hr : rootProfile r a = 0) (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (newRoot l ss r) a < rootProfile (oldRoot l ss r) a := by
  exact TBRAdjacency.reroot_profile_strict l r ss a hss hl hr hs

/-- Corollary 5.4 (literal spine); exact manuscript statement in the formal model. -/
theorem reroot_profiles_differ (l r : RTree A) (ss : List (RTree A))
    (hss : ss ≠ []) (hlr : Disjoint (leafset l) (leafset r))
    (hls : ∀ s ∈ ss, Disjoint (leafset l) (leafset s)) :
    ∃ a, rootProfile (oldRoot l ss r) a ≠ rootProfile (newRoot l ss r) a := by
  exact TBRAdjacency.reroot_profiles_differ l r ss hss hlr hls

end Rooting

section Main

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Theorem 6.1; exact manuscript statement in the formal model. -/
theorem tbr_adjacency_from_spr {I : Type*} [Fintype I]
    (w : I → Joined A B) (S : I → Prop)
    (f : Joined A B →ₗ[ℝ] ℝ) (c : ℝ) (splitFace : Exposes w f c S)
    (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁)
    (rankone : ∀ t, S t → w t = glue (leftProj (w t)) (rightProj (w t)))
    (gA : Component A →ₗ[ℝ] ℝ) (gB : Component B →ₗ[ℝ] ℝ) (a b : ℝ)
    (sprA : ∀ t, S t → gA (leftProj (w t)) ≤ a ∧
      (gA (leftProj (w t)) = a ↔ leftProj (w t) = u₀ ∨ leftProj (w t) = u₁))
    (sprB : ∀ t, S t → gB (rightProj (w t)) ≤ b ∧
      (gB (rightProj (w t)) = b ↔ rightProj (w t) = v₀ ∨ rightProj (w t) = v₁))
    (fourInSplit : ∀ t, Four u₀ u₁ v₀ v₁ (w t) → S t)
    (i : A) (j : B) (hp : profile u₀ i ≠ profile u₁ i)
    (hq : profile v₀ j ≠ profile v₁ j) :
    ∃ F : Joined A B →ₗ[ℝ] ℝ, ∃ m : ℝ,
      Exposes w F m (fun t => Diagonal u₀ u₁ v₀ v₁ (w t)) := by
  exact TBRAdjacency.tbr_adjacency_from_spr w S f c splitFace u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁ rankone gA gB a b sprA sprB fourInSplit i j hp hq

/-- Theorem 6.2; exact manuscript statement in the formal model. -/
theorem rooted_tbr_adjacency [DecidableEq A] [DecidableEq B]
    {I : Type*} [Fintype I]
    (w : I → Joined A B) (S : I → Prop)
    (splitFace : Exposes w (-crossSum) (-1) S)
    (lA rA : RTree A) (sA : List (RTree A))
    (lB rB : RTree B) (sB : List (RTree B))
    (hAs : sA ≠ []) (hBs : sB ≠ [])
    (hAr : Disjoint (leafset lA) (leafset rA))
    (hBr : Disjoint (leafset lB) (leafset rB))
    (hAm : ∀ s ∈ sA, Disjoint (leafset lA) (leafset s))
    (hBm : ∀ s ∈ sB, Disjoint (leafset lB) (leafset s))
    (rankone : ∀ t, S t → w t = glue (leftProj (w t)) (rightProj (w t)))
    (gA : Component A →ₗ[ℝ] ℝ) (gB : Component B →ₗ[ℝ] ℝ) (a b : ℝ)
    (sprA : ∀ t, S t → gA (leftProj (w t)) ≤ a ∧
      (gA (leftProj (w t)) = a ↔
        leftProj (w t) = encode (oldRoot lA sA rA) ∨
        leftProj (w t) = encode (newRoot lA sA rA)))
    (sprB : ∀ t, S t → gB (rightProj (w t)) ≤ b ∧
      (gB (rightProj (w t)) = b ↔
        rightProj (w t) = encode (oldRoot lB sB rB) ∨
        rightProj (w t) = encode (newRoot lB sB rB)))
    (oldOccurs : ∃ t, w t = glue (encode (oldRoot lA sA rA)) (encode (oldRoot lB sB rB)))
    (newOccurs : ∃ t, w t = glue (encode (newRoot lA sA rA)) (encode (newRoot lB sB rB))) :
    ExposedEdge w
      (glue (encode (oldRoot lA sA rA)) (encode (oldRoot lB sB rB)))
      (glue (encode (newRoot lA sA rA)) (encode (newRoot lB sB rB))) := by
  exact TBRAdjacency.rooted_tbr_adjacency w S splitFace lA rA sA lB rB sB hAs hBs hAr hBr hAm hBm rankone gA gB a b sprA sprB oldOccurs newOccurs

end Main

end TBRAdjacencyChallenge
