import Mathlib

/-! Independent statements of every numbered new result of the paper.
Only the theorem placeholders below contain intentional `sorry` terms.
The final target explicitly assumes the published split/SPR certificates and
the graph-to-block rank-one bridge. It proves a genuine exposed edge, including
endpoint distinctness and occurrence. The Challenge imports no solution code.
The ordinary unrooted-graph interpretation is explained in the manuscript.
-/

-- BEGIN SHARED DEFINITIONS
namespace TBRAdjacency

abbrev Component (A : Type*) := (Sum (A × A) A) → ℝ
abbrev Joined (A B : Type*) := (Sum (A × A) (Sum (B × B) (A × B))) → ℝ

def profile {A : Type*} (u : Component A) (a : A) : ℝ := u (.inr a)

def Normalized {A : Type*} [Fintype A] (u : Component A) : Prop :=
  ∑ a, profile u a = 1

def glue {A B : Type*} (u : Component A) (v : Component B) : Joined A B
  | .inl aa => u (.inl aa)
  | .inr (.inl bb) => v (.inl bb)
  | .inr (.inr (a, b)) => profile u a * profile v b

def Exposes {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : I → E) (f : E →ₗ[ℝ] ℝ) (m : ℝ) (P : I → Prop) : Prop :=
  (∀ i, f (w i) ≤ m) ∧ (∀ i, f (w i) = m ↔ P i)

/-- Two distinct, present vertices isolated by one supporting linear
functional. This is an edge of the convex hull of the finite range of `w`. -/
def ExposedEdge {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : I → E) (x y : E) : Prop :=
  x ≠ y ∧ (∃ i, w i = x) ∧ (∃ j, w j = y) ∧
    ∃ f : E →ₗ[ℝ] ℝ, ∃ m : ℝ,
      Exposes w f m (fun i => w i = x ∨ w i = y)

def Four {A B : Type*} (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (x : Joined A B) : Prop :=
  x = glue u₀ v₀ ∨ x = glue u₀ v₁ ∨ x = glue u₁ v₀ ∨ x = glue u₁ v₁

def Diagonal {A B : Type*} (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (x : Joined A B) : Prop := x = glue u₀ v₀ ∨ x = glue u₁ v₁

def scalarScore (a b c d p q : ℝ) : ℝ :=
  (a - b) * (c - d) * (4 * p * q - 2 * (c + d) * p - 2 * (a + b) * q)

/-- A literal rooted binary component. Leaf labels can be arbitrary; the tree
application uses globally distinct labels. -/
inductive RTree (A : Type*) where
  | leaf : A → RTree A
  | fork : RTree A → RTree A → RTree A
deriving DecidableEq

noncomputable def rootProfile {A : Type*} [DecidableEq A] : RTree A → A → ℝ
  | .leaf b, a => if a = b then 1 else 0
  | .fork l r, a => (rootProfile l a + rootProfile r a) / 2

def leafset {A : Type*} [DecidableEq A] : RTree A → Finset A
  | .leaf a => {a}
  | .fork l r => leafset l ∪ leafset r

noncomputable def insideWeight {A : Type*} [DecidableEq A] : RTree A → A → A → ℝ
  | .leaf _, _, _ => 0
  | .fork l r, a, b => insideWeight l a b + insideWeight r a b +
      (rootProfile l a * rootProfile r b + rootProfile r a * rootProfile l b) / 2

noncomputable def encode {A : Type*} [DecidableEq A] (t : RTree A) : Component A
  | .inl (a, b) => insideWeight t a b
  | .inr a => rootProfile t a

def rightComb {A : Type*} : List (RTree A) → RTree A → RTree A
  | [], r => r
  | s :: ss, r => .fork s (rightComb ss r)

def leftComb {A : Type*} : RTree A → List (RTree A) → RTree A
  | l, [] => l
  | l, s :: ss => leftComb (.fork l s) ss

def oldRoot {A : Type*} (l : RTree A) (ss : List (RTree A)) (r : RTree A) :=
  RTree.fork l (rightComb ss r)

def newRoot {A : Type*} (l : RTree A) (ss : List (RTree A)) (r : RTree A) :=
  RTree.fork (leftComb l ss) r

section Marginals

variable {A B : Type*} [Fintype A] [Fintype B]

def crossSum : Joined A B →ₗ[ℝ] ℝ :=
  ∑ a, ∑ b, LinearMap.proj (.inr (.inr (a,b)))

/-- Linear contraction of the B side to one marked leaf. -/
def leftProj : Joined A B →ₗ[ℝ] Component A where
  toFun x := fun c => match c with
    | .inl aa => x (.inl aa)
    | .inr a => ∑ b, x (.inr (.inr (a, b)))
  map_add' x y := by
    ext c
    cases c <;> simp [Finset.sum_add_distrib]
  map_smul' z x := by
    ext c
    cases c <;> simp [Finset.mul_sum]

/-- Linear contraction of the A side to one marked leaf. -/
def rightProj : Joined A B →ₗ[ℝ] Component B where
  toFun x := fun c => match c with
    | .inl bb => x (.inr (.inl bb))
    | .inr b => ∑ a, x (.inr (.inr (a, b)))
  map_add' x y := by
    ext c
    cases c <;> simp [Finset.sum_add_distrib]
  map_smul' z x := by
    ext c
    cases c <;> simp [Finset.mul_sum]

/-- A linear correlation objective. The extra positive-square factor avoids
division and automatically handles either sign of each profile difference. -/
def correlation (a b c d : ℝ) (i : A) (j : B) : Joined A B →ₗ[ℝ] ℝ :=
  ((a-b)*(c-d)) •
    ((4 : ℝ) • LinearMap.proj (.inr (.inr (i,j))) -
     (2*(c+d)) • ((LinearMap.proj (.inr i)).comp leftProj) -
     (2*(a+b)) • ((LinearMap.proj (.inr j)).comp rightProj))

end Marginals

end TBRAdjacency
-- END SHARED DEFINITIONS

namespace TBRAdjacencyChallenge

open TBRAdjacency

section FiniteExposure


/-- Lemma 2.1; exact manuscript statement in the formal model. -/
theorem finite_strict_bound {I : Type*} [Fintype I] (r : I → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, r i < M := by
  sorry

/-- Lemma 2.2; exact manuscript statement in the formal model. -/
theorem refine_exposure {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (w : I → E) (f g : E →ₗ[ℝ] ℝ) (c d : ℝ) (P Q : I → Prop)
    (hf : Exposes w f c P)
    (hg : ∀ i, P i → g (w i) ≤ d)
    (heq : ∀ i, P i → (g (w i) = d ↔ Q i)) :
    ∃ M : ℝ, 0 < M ∧ Exposes w (M • f + g) (M * c + d) (fun i => P i ∧ Q i) := by
  sorry

end FiniteExposure

section Gluing

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Lemma 3.1 (left); exact manuscript statement in the formal model. -/
theorem leftProj_glue (u : Component A) (v : Component B) (hv : Normalized v) :
    leftProj (glue u v) = u := by
  sorry

/-- Lemma 3.1 (right); exact manuscript statement in the formal model. -/
theorem rightProj_glue (u : Component A) (v : Component B) (hu : Normalized u) :
    rightProj (glue u v) = v := by
  sorry

/-- Lemma 3.1 (cut); exact manuscript statement in the formal model. -/
theorem crossSum_glue (u : Component A) (v : Component B)
    (hu : Normalized u) (hv : Normalized v) : crossSum (glue u v) = 1 := by
  sorry

/-- Lemma 3.3 (split membership); exact manuscript statement in the formal model. -/
theorem four_in_split {I : Type*} (w : I → Joined A B) (S : I → Prop)
    (splitFace : Exposes w (-crossSum) (-1) S)
    (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁) :
    ∀ t, Four u₀ u₁ v₀ v₁ (w t) → S t := by
  sorry

/-- Lemma 3.2; exact manuscript statement in the formal model. -/
theorem four_iff_marginals (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (hu₀ : Normalized u₀) (hu₁ : Normalized u₁)
    (hv₀ : Normalized v₀) (hv₁ : Normalized v₁)
    (x : Joined A B) (hx : x = glue (leftProj x) (rightProj x)) :
    Four u₀ u₁ v₀ v₁ x ↔
      (leftProj x = u₀ ∨ leftProj x = u₁) ∧
      (rightProj x = v₀ ∨ rightProj x = v₁) := by
  sorry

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
  sorry

end Gluing

section Diagonal

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Lemma 4.1 (diagonal tie); exact manuscript statement in the formal model. -/
theorem scalar_diagonal (a b c d : ℝ) :
    scalarScore a b c d a c = scalarScore a b c d b d := by
  sorry

/-- Lemma 4.1 (exact gaps); exact manuscript statement in the formal model. -/
theorem scalar_gaps (a b c d : ℝ) :
    scalarScore a b c d a c - scalarScore a b c d a d =
        2*(a-b)^2*(c-d)^2 ∧
    scalarScore a b c d a c - scalarScore a b c d b c =
        2*(a-b)^2*(c-d)^2 := by
  sorry

/-- Lemma 4.1 (strictness); exact manuscript statement in the formal model. -/
theorem scalar_off_strict (a b c d : ℝ) (hab : a ≠ b) (hcd : c ≠ d) :
    scalarScore a b c d a d < scalarScore a b c d a c ∧
    scalarScore a b c d b c < scalarScore a b c d a c := by
  sorry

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
  sorry

/-- Lemma 4.3; exact manuscript statement in the formal model. -/
theorem four_moment_independence (a b c d r₀₀ r₀₁ r₁₀ r₁₁ : ℝ)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hs : r₀₀+r₀₁+r₁₀+r₁₁ = 0)
    (hp : (r₀₀+r₀₁)*a + (r₁₀+r₁₁)*b = 0)
    (hq : (r₀₀+r₁₀)*c + (r₀₁+r₁₁)*d = 0)
    (hm : r₀₀*a*c + r₀₁*a*d + r₁₀*b*c + r₁₁*b*d = 0) :
    r₀₀ = 0 ∧ r₀₁ = 0 ∧ r₁₀ = 0 ∧ r₁₁ = 0 := by
  sorry

/-- Lemma 4.4; exact manuscript statement in the formal model. -/
theorem flat_parallelogram (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (h : (∀ a, profile u₀ a = profile u₁ a) ∨
      (∀ b, profile v₀ b = profile v₁ b)) :
    glue u₀ v₀ + glue u₁ v₁ = glue u₀ v₁ + glue u₁ v₀ := by
  sorry

/-- Lemma 4.5; exact manuscript statement in the formal model. -/
theorem parallelogram_tie {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀₀ x₀₁ x₁₀ x₁₁ : E) (f : E →ₗ[ℝ] ℝ) (m : ℝ)
    (hp : x₀₀+x₁₁ = x₀₁+x₁₀)
    (h00 : f x₀₀ = m) (h11 : f x₁₁ = m)
    (h01 : f x₀₁ ≤ m) (h10 : f x₁₀ ≤ m) :
    f x₀₁ = m ∧ f x₁₀ = m := by
  sorry

end Diagonal

section Rooting

variable {A : Type*} [DecidableEq A]

/-- Lemma 5.1 (nonnegativity); exact manuscript statement in the formal model. -/
theorem rootProfile_nonneg (t : RTree A) (a : A) : 0 ≤ rootProfile t a := by
  sorry

/-- Lemma 5.1 (support); exact manuscript statement in the formal model. -/
theorem rootProfile_pos_iff (t : RTree A) (a : A) :
    0 < rootProfile t a ↔ a ∈ leafset t := by
  sorry

/-- Lemma 5.1 (normalization); exact manuscript statement in the formal model. -/
theorem rootProfile_sum [Fintype A] (t : RTree A) : ∑ a, rootProfile t a = 1 := by
  sorry

/-- Lemma 5.1 (positive coordinate); exact manuscript statement in the formal model. -/
theorem exists_positive_profile (t : RTree A) : ∃ a, 0 < rootProfile t a := by
  sorry

/-- Lemma 5.2; exact manuscript statement in the formal model. -/
theorem reroot_profile_formula (l r : RTree A) (ss : List (RTree A)) (a : A)
    (hr : rootProfile r a = 0) (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (oldRoot l ss r) a = rootProfile l a / 2 ∧
    rootProfile (newRoot l ss r) a =
      (rootProfile l a / 2) * (1/2:ℝ)^ss.length := by
  sorry

/-- Theorem 5.3; exact manuscript statement in the formal model. -/
theorem reroot_profile_strict (l r : RTree A) (ss : List (RTree A)) (a : A)
    (hss : ss ≠ []) (hl : 0 < rootProfile l a)
    (hr : rootProfile r a = 0) (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (newRoot l ss r) a < rootProfile (oldRoot l ss r) a := by
  sorry

/-- Corollary 5.4 (literal spine); exact manuscript statement in the formal model. -/
theorem reroot_profiles_differ (l r : RTree A) (ss : List (RTree A))
    (hss : ss ≠ []) (hlr : Disjoint (leafset l) (leafset r))
    (hls : ∀ s ∈ ss, Disjoint (leafset l) (leafset s)) :
    ∃ a, rootProfile (oldRoot l ss r) a ≠ rootProfile (newRoot l ss r) a := by
  sorry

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
  sorry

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
  sorry

end Main

end TBRAdjacencyChallenge
