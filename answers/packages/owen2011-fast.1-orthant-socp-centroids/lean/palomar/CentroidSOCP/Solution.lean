import CentroidSOCP.Main

noncomputable section
open scoped BigOperators

namespace CentroidSOCPChallenge
open CentroidSOCP

/-- Paper Theorem 1. -/
theorem cone_upper_bound {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {c d : K → ℝ} {a : I → ℝ} {b : J → ℝ} {v : I → ℝ} {w : J → ℝ}
    (hsym : Symmetric C)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j)
    (hleft : Admissible C (start (J := J) (c + d) (fun _ => 1)))
    (hright : Admissible C (finish (I := I) (c + d) (fun _ => 1)))
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b))
    (hcone : ConeFeasible C a b v w) :
    intrinsicDistance C (start c a) (finish d b) ^ 2 ≤ coneValue c d a b v w := by
  exact CentroidSOCP.cone_upper_bound hsym hc hd ha hb hleft hright hx hy hcone

/-- Paper Theorem 2(a). -/
theorem proper_support_cone {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {c d : K → ℝ} {a : I → ℝ} {b : J → ℝ} {H : Type*} [Fintype H] [DecidableEq H]
    (left : I → Option H) (right : J → Option H) (A B : H → ℝ)
    (hA : ∀ h, 0 < A h) (hB : ∀ h, 0 < B h)
    (hleft : ∀ h, (∑ i, if left i = some h then a i ^ 2 else 0) = A h ^ 2)
    (hright : ∀ h, (∑ j, if right j = some h then b j ^ 2 else 0) = B h ^ 2)
    (hratio : ∀ i j, ¬ C (.inr (.inl i)) (.inr (.inr j)) → a i * b j ≠ 0 →
      ∃ h g, left i = some h ∧ right j = some g ∧ A h * B g ≤ A g * B h) :
    ConeFeasible C a b
      (fun i => (left i).elim 0 (fun h => B h / A h * a i ^ 2))
      (fun j => (right j).elim 0 (fun h => A h / B h * b j ^ 2)) ∧
    coneValue c d a b
      (fun i => (left i).elim 0 (fun h => B h / A h * a i ^ 2))
      (fun j => (right j).elim 0 (fun h => A h / B h * b j ^ 2)) =
        baseline c d a b + 2 * ∑ h, A h * B h := by
  exact CentroidSOCP.proper_support_cone left right A B hA hB hleft hright hratio

/-- Paper Theorem 2(b). -/
theorem epigraph_from_geodesic_support {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {c d : K → ℝ} {a : I → ℝ} {b : J → ℝ} {H : Type*} [Fintype H] [DecidableEq H]
    (hsym : Symmetric C)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j)
    (hleftEnv : Admissible C (start (J := J) (c + d) (fun _ => 1)))
    (hrightEnv : Admissible C (finish (I := I) (c + d) (fun _ => 1)))
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b))
    (left : I → Option H) (right : J → Option H) (A B : H → ℝ)
    (hA : ∀ h, 0 < A h) (hB : ∀ h, 0 < B h)
    (hleft : ∀ h, (∑ i, if left i = some h then a i ^ 2 else 0) = A h ^ 2)
    (hright : ∀ h, (∑ j, if right j = some h then b j ^ 2 else 0) = B h ^ 2)
    (hratio : ∀ i j, ¬ C (.inr (.inl i)) (.inr (.inr j)) → a i * b j ≠ 0 →
      ∃ h g, left i = some h ∧ right j = some g ∧ A h * B g ≤ A g * B h)
    (hgeodesic : intrinsicDistance C (start c a) (finish d b) ^ 2 =
      baseline c d a b + 2 * ∑ h, A h * B h) (r : ℝ) :
    (∃ v : I → ℝ, ∃ w : J → ℝ,
      ConeFeasible C a b v w ∧ coneValue c d a b v w ≤ r) ↔
        intrinsicDistance C (start c a) (finish d b) ^ 2 ≤ r := by
  exact CentroidSOCP.epigraph_from_geodesic_support hsym hc hd ha hb hleftEnv hrightEnv hx hy left right A B hA hB hleft hright hratio hgeodesic r

/-- Paper Theorem 3(a). -/
theorem restriction_contraction {E : Type*} [Fintype E] [DecidableEq E] {C : E → E → Prop} (U : Finset E) {x y : E → ℝ}
    (hx : Admissible C x) (hy : Admissible C y) :
    intrinsicDistance C (restrict U x) (restrict U y) ≤ intrinsicDistance C x y := by
  exact CentroidSOCP.restriction_contraction U hx hy

/-- Paper Theorem 3(b). -/
theorem frechet_restriction {E : Type*} [Fintype E] [DecidableEq E] {C : E → E → Prop} {M : Type*} [Fintype M]
    (U : Finset E) (weight : M → ℝ) (data : M → E → ℝ)
    (hw : ∀ m, 0 ≤ weight m) (hdata : ∀ m, Admissible C (data m))
    (hsupport : ∀ m, Supported U (data m)) {x : E → ℝ} (hx : Admissible C x) :
    frechet C weight data (restrict U x) ≤ frechet C weight data x := by
  exact CentroidSOCP.frechet_restriction U weight data hw hdata hsupport hx

/-- Paper Theorem 4(a). -/
theorem candidate_sound {E : Type*} [DecidableEq E] {C : E → E → Prop} {U K S : Finset E} (hsym : Symmetric C) (hcover : VertexCover C U K)
    (hS : S ∈ candidates C U K) : S ⊆ U ∧ CompatibleSet C S := by
  exact CentroidSOCP.candidate_sound hsym hcover hS

/-- Paper Theorem 4(b). -/
theorem candidate_covers {E : Type*} [DecidableEq E] {C : E → E → Prop} {U K S : Finset E} (hSU : S ⊆ U) (hcompat : CompatibleSet C S) :
    ∃ T ∈ candidates C U K, S ⊆ T := by
  exact CentroidSOCP.candidate_covers hSU hcompat

/-- Paper Theorem 4(c). -/
theorem candidate_count {E : Type*} [DecidableEq E] (C : E → E → Prop) (U K : Finset E) :
    (candidates C U K).card ≤ 2 ^ K.card := by
  exact CentroidSOCP.candidate_count C U K

/-- Paper Theorem 4(d). -/
theorem global_from_candidates {E M : Type*} [Fintype E] [DecidableEq E] [Fintype M]
    {C : E → E → Prop} {U K : Finset E}
    (weight : M → ℝ) (data : M → E → ℝ)
    (hw : ∀ m, 0 ≤ weight m) (hdata : ∀ m, Admissible C (data m))
    (hsupport : ∀ m, Supported U (data m)) (x : E → ℝ)
    (hlocal : ∀ S ∈ candidates C U K, ∀ y : E → ℝ,
      Admissible C y → Supported S y → frechet C weight data x ≤ frechet C weight data y) :
    ∀ y : E → ℝ, Admissible C y → frechet C weight data x ≤ frechet C weight data y := by
  exact CentroidSOCP.global_from_candidates weight data hw hdata hsupport x hlocal

/-- Paper Lemma 5(a). -/
theorem cone_time_order {a b v w : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hcone : (a * b) ^ 2 ≤ v * w) : leftTime a v ≤ rightTime b w := by
  exact CentroidSOCP.cone_time_order hb hv hw hcone

/-- Paper Lemma 5(b). -/
theorem trim_zero_rows {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {c d : K → ℝ} {a : I → ℝ} {b : J → ℝ} {v : I → ℝ} {w : J → ℝ} (h : ConeFeasible C a b v w) :
    ConeFeasible C a b (fun i => if a i = 0 then 0 else v i) w ∧
    coneValue c d a b (fun i => if a i = 0 then 0 else v i) w ≤
      coneValue c d a b v w := by
  exact CentroidSOCP.trim_zero_rows h

/-- Paper Lemma 5(c). -/
theorem rotated_cone_iff {a b v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    l2 (fun r : Fin 2 => if r = 0 then 2 * a * b else v - w) ≤ v + w ↔
      (a * b) ^ 2 ≤ v * w := by
  exact CentroidSOCP.rotated_cone_iff hv hw

/-- Paper Lemma 6(a). -/
theorem grid_exists {I J : Type*} [Fintype I] [Fintype J]
    (τ : I → ℝ) (σ : J → ℝ)
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hσ : ∀ j, 0 ≤ σ j ∧ σ j ≤ 1) :
    Nonempty (Grid τ σ) := by
  exact CentroidSOCP.grid_exists τ σ hτ hσ

/-- Paper Lemma 6(b). -/
theorem timed_upper_bound {E : Type*} [Fintype E] {C : E → E → Prop} {x y : E → ℝ} (hx : Admissible C x) (hy : Admissible C y)
    (p : TimedChain C x y) (hunit : p.duration = 1) :
    intrinsicDistance C x y ^ 2 ≤ p.energy := by
  exact CentroidSOCP.timed_upper_bound hx hy p hunit

end CentroidSOCPChallenge
