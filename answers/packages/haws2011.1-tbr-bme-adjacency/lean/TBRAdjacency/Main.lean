import TBRAdjacency.Diagonal
import TBRAdjacency.Rooting

namespace TBRAdjacency

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Theorem 6.1: the new TBR implication, relative to the separately stated
published split-face and component SPR exposure certificates. In the tree
application both endpoints occur among `w`; this yields a genuine edge. -/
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
  obtain ⟨F,m,hF⟩ := four_exposure w S f c splitFace u₀ u₁ v₀ v₁
    hu₀ hu₁ hv₀ hv₁ rankone gA gB a b sprA sprB fourInSplit
  exact diagonal_exposure w u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁ F m hF i j hp hq

/-- Theorem 6.2: graph-facing specialization to the two literal rerooting
spines of a TBR move. Normalization and changing profiles are proved here;
published split/SPR statements remain explicit source hypotheses. -/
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
  obtain ⟨i,hi⟩ := reroot_profiles_differ lA rA sA hAs hAr hAm
  obtain ⟨j,hj⟩ := reroot_profiles_differ lB rB sB hBs hBr hBm
  have fourInSplit := four_in_split w S splitFace
    (encode (oldRoot lA sA rA)) (encode (newRoot lA sA rA))
    (encode (oldRoot lB sB rB)) (encode (newRoot lB sB rB))
    (encode_normalized _) (encode_normalized _) (encode_normalized _) (encode_normalized _)
  obtain ⟨F,m,hF⟩ := tbr_adjacency_from_spr w S (-crossSum) (-1) splitFace
    (encode (oldRoot lA sA rA)) (encode (newRoot lA sA rA))
    (encode (oldRoot lB sB rB)) (encode (newRoot lB sB rB))
    (encode_normalized _) (encode_normalized _) (encode_normalized _) (encode_normalized _)
    rankone gA gB a b sprA sprB fourInSplit i j hi hj
  have hne : glue (encode (oldRoot lA sA rA)) (encode (oldRoot lB sB rB)) ≠
      glue (encode (newRoot lA sA rA)) (encode (newRoot lB sB rB)) := by
    intro h
    have hp := congrArg leftProj h
    rw [leftProj_glue _ _ (encode_normalized _), leftProj_glue _ _ (encode_normalized _)] at hp
    exact hi (congrArg (fun u => profile u i) hp)
  exact ⟨hne,oldOccurs,newOccurs,F,m,hF⟩

end TBRAdjacency
