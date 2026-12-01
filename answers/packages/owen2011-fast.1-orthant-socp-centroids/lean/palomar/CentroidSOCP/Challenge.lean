import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace CentroidSOCP

abbrev Axis (K I J : Type*) := K ⊕ (I ⊕ J)

def l2 {E : Type*} [Fintype E] (x : E → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ E)‖

def Admissible {E : Type*} (C : E → E → Prop) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ e f, x e ≠ 0 → x f ≠ 0 → C e f

def SameOrthant {E : Type*} (C : E → E → Prop) (x y : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, 0 ≤ y e) ∧
    ∀ e f, (x e ≠ 0 ∨ y e ≠ 0) → (x f ≠ 0 ∨ y f ≠ 0) → C e f

universe u

inductive Chain {E : Type u} (C : E → E → Prop) : (E → ℝ) → (E → ℝ) → Type u
  | nil (x) : Chain C x x
  | cons {x y z} (segment : SameOrthant C x y) (tail : Chain C y z) : Chain C x z

def Chain.length {E : Type*} [Fintype E] {C : E → E → Prop} :
    {x y : E → ℝ} → Chain C x y → ℝ
  | _, _, .nil _ => 0
  | x, _, .cons (y := y) _ p => l2 (x - y) + p.length

def intrinsicDistance {E : Type*} [Fintype E] (C : E → E → Prop)
    (x y : E → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : Chain C x y, p.length = r}

/-- A path with a strictly positive duration attached to every segment. -/
inductive TimedChain {E : Type u} (C : E → E → Prop) : (E → ℝ) → (E → ℝ) → Type u
  | nil (x) : TimedChain C x x
  | cons {x y z} (segment : SameOrthant C x y) (dt : ℝ) (positive : 0 < dt)
      (tail : TimedChain C y z) : TimedChain C x z

def TimedChain.path {E : Type*} {C : E → E → Prop} :
    {x y : E → ℝ} → TimedChain C x y → Chain C x y
  | _, _, .nil x => .nil x
  | _, _, .cons h _ _ p => .cons h p.path

def TimedChain.duration {E : Type*} {C : E → E → Prop} :
    {x y : E → ℝ} → TimedChain C x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons _ dt _ p => dt + p.duration

def TimedChain.energy {E : Type*} [Fintype E] {C : E → E → Prop} :
    {x y : E → ℝ} → TimedChain C x y → ℝ
  | _, _, .nil _ => 0
  | x, _, .cons (y := y) _ dt _ p => l2 (x - y) ^ 2 / dt + p.energy

def start {K I J : Type*} (c : K → ℝ) (a : I → ℝ) : Axis K I J → ℝ
  | .inl k => c k
  | .inr (.inl i) => a i
  | .inr (.inr _) => 0

def finish {K I J : Type*} (d : K → ℝ) (b : J → ℝ) : Axis K I J → ℝ
  | .inl k => d k
  | .inr (.inl _) => 0
  | .inr (.inr j) => b j

def baseline {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    (c d : K → ℝ) (a : I → ℝ) (b : J → ℝ) : ℝ :=
  (∑ k, (c k - d k) ^ 2) + (∑ i, a i ^ 2) + ∑ j, b j ^ 2

def retire (a τ t : ℝ) : ℝ := a * (max (τ - t) 0 / τ)
def appear (b σ t : ℝ) : ℝ := b * (max (t - σ) 0 / (1 - σ))

def schedule {K I J : Type*} (c d : K → ℝ) (a τ : I → ℝ) (b σ : J → ℝ)
    (t : ℝ) : Axis K I J → ℝ
  | .inl k => (1 - t) * c k + t * d k
  | .inr (.inl i) => retire (a i) (τ i) t
  | .inr (.inr j) => appear (b j) (σ j) t

/-- Every switch is a grid vertex. The cut conditions are the equivalent
interval formulation, including switches at either endpoint. -/
structure Grid {I J : Type*} (τ : I → ℝ) (σ : J → ℝ) where
  n : ℕ
  time : Fin (n + 1) → ℝ
  first : time 0 = 0
  last : time (Fin.last n) = 1
  increasing : StrictMono time
  left_cut : ∀ r : Fin n, ∀ i, time r.succ ≤ τ i ∨ τ i ≤ time r.castSucc
  right_cut : ∀ r : Fin n, ∀ j, time r.succ ≤ σ j ∨ σ j ≤ time r.castSucc

def leftTime (a v : ℝ) : ℝ := a ^ 2 / (a ^ 2 + v)
def rightTime (b w : ℝ) : ℝ := w / (b ^ 2 + w)

/-- This is a finite product of rotated second-order cones. No metric
inequality or optimality assertion is included among its fields. -/
structure ConeFeasible {K I J : Type*}
    (C : Axis K I J → Axis K I J → Prop)
    (a : I → ℝ) (b : J → ℝ) (v : I → ℝ) (w : J → ℝ) : Prop where
  v_nonneg : ∀ i, 0 ≤ v i
  w_nonneg : ∀ j, 0 ≤ w j
  product : ∀ i j, ¬ C (.inr (.inl i)) (.inr (.inr j)) →
    (a i * b j) ^ 2 ≤ v i * w j

def coneValue {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    (c d : K → ℝ) (a : I → ℝ) (b : J → ℝ) (v : I → ℝ) (w : J → ℝ) : ℝ :=
  baseline c d a b + (∑ i, v i) + ∑ j, w j

def restrict {E : Type*} [DecidableEq E] (U : Finset E) (x : E → ℝ) : E → ℝ :=
  fun e => if e ∈ U then x e else 0

def Supported {E : Type*} (U : Finset E) (x : E → ℝ) : Prop :=
  ∀ e, e ∉ U → x e = 0

def CompatibleSet {E : Type*} (C : E → E → Prop) (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, C e f

def VertexCover {E : Type*} (C : E → E → Prop) (U K : Finset E) : Prop :=
  K ⊆ U ∧ ∀ e ∈ U, ∀ f ∈ U, ¬ C e f → e ∈ K ∨ f ∈ K

def completion {E : Type*} [DecidableEq E]
    (C : E → E → Prop) (U K A : Finset E) : Finset E := by
  classical
  exact A ∪ (U \ K).filter (fun e => ∀ f ∈ A, C f e)

def candidates {E : Type*} [DecidableEq E]
    (C : E → E → Prop) (U K : Finset E) : Finset (Finset E) := by
  classical
  exact (K.powerset.filter (CompatibleSet C)).image (completion C U K)

def frechet {E M : Type*} [Fintype E] [Fintype M]
    (C : E → E → Prop) (weight : M → ℝ) (data : M → E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ m, weight m * intrinsicDistance C x (data m) ^ 2

end CentroidSOCP
-- END SHARED DEFINITIONS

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
  sorry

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
  sorry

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
  sorry

/-- Paper Theorem 3(a). -/
theorem restriction_contraction {E : Type*} [Fintype E] [DecidableEq E] {C : E → E → Prop} (U : Finset E) {x y : E → ℝ}
    (hx : Admissible C x) (hy : Admissible C y) :
    intrinsicDistance C (restrict U x) (restrict U y) ≤ intrinsicDistance C x y := by
  sorry

/-- Paper Theorem 3(b). -/
theorem frechet_restriction {E : Type*} [Fintype E] [DecidableEq E] {C : E → E → Prop} {M : Type*} [Fintype M]
    (U : Finset E) (weight : M → ℝ) (data : M → E → ℝ)
    (hw : ∀ m, 0 ≤ weight m) (hdata : ∀ m, Admissible C (data m))
    (hsupport : ∀ m, Supported U (data m)) {x : E → ℝ} (hx : Admissible C x) :
    frechet C weight data (restrict U x) ≤ frechet C weight data x := by
  sorry

/-- Paper Theorem 4(a). -/
theorem candidate_sound {E : Type*} [DecidableEq E] {C : E → E → Prop} {U K S : Finset E} (hsym : Symmetric C) (hcover : VertexCover C U K)
    (hS : S ∈ candidates C U K) : S ⊆ U ∧ CompatibleSet C S := by
  sorry

/-- Paper Theorem 4(b). -/
theorem candidate_covers {E : Type*} [DecidableEq E] {C : E → E → Prop} {U K S : Finset E} (hSU : S ⊆ U) (hcompat : CompatibleSet C S) :
    ∃ T ∈ candidates C U K, S ⊆ T := by
  sorry

/-- Paper Theorem 4(c). -/
theorem candidate_count {E : Type*} [DecidableEq E] (C : E → E → Prop) (U K : Finset E) :
    (candidates C U K).card ≤ 2 ^ K.card := by
  sorry

/-- Paper Theorem 4(d). -/
theorem global_from_candidates {E M : Type*} [Fintype E] [DecidableEq E] [Fintype M]
    {C : E → E → Prop} {U K : Finset E}
    (weight : M → ℝ) (data : M → E → ℝ)
    (hw : ∀ m, 0 ≤ weight m) (hdata : ∀ m, Admissible C (data m))
    (hsupport : ∀ m, Supported U (data m)) (x : E → ℝ)
    (hlocal : ∀ S ∈ candidates C U K, ∀ y : E → ℝ,
      Admissible C y → Supported S y → frechet C weight data x ≤ frechet C weight data y) :
    ∀ y : E → ℝ, Admissible C y → frechet C weight data x ≤ frechet C weight data y := by
  sorry

/-- Paper Lemma 5(a). -/
theorem cone_time_order {a b v w : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hcone : (a * b) ^ 2 ≤ v * w) : leftTime a v ≤ rightTime b w := by
  sorry

/-- Paper Lemma 5(b). -/
theorem trim_zero_rows {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {c d : K → ℝ} {a : I → ℝ} {b : J → ℝ} {v : I → ℝ} {w : J → ℝ} (h : ConeFeasible C a b v w) :
    ConeFeasible C a b (fun i => if a i = 0 then 0 else v i) w ∧
    coneValue c d a b (fun i => if a i = 0 then 0 else v i) w ≤
      coneValue c d a b v w := by
  sorry

/-- Paper Lemma 5(c). -/
theorem rotated_cone_iff {a b v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    l2 (fun r : Fin 2 => if r = 0 then 2 * a * b else v - w) ≤ v + w ↔
      (a * b) ^ 2 ≤ v * w := by
  sorry

/-- Paper Lemma 6(a). -/
theorem grid_exists {I J : Type*} [Fintype I] [Fintype J]
    (τ : I → ℝ) (σ : J → ℝ)
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hσ : ∀ j, 0 ≤ σ j ∧ σ j ≤ 1) :
    Nonempty (Grid τ σ) := by
  sorry

/-- Paper Lemma 6(b). -/
theorem timed_upper_bound {E : Type*} [Fintype E] {C : E → E → Prop} {x y : E → ℝ} (hx : Admissible C x) (hy : Admissible C y)
    (p : TimedChain C x y) (hunit : p.duration = 1) :
    intrinsicDistance C x y ^ 2 ≤ p.energy := by
  sorry

end CentroidSOCPChallenge
