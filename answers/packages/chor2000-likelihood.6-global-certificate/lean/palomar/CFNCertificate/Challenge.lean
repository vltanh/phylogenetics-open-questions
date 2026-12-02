import Mathlib

open scoped BigOperators

noncomputable section

namespace CFNCertificateChallenge

local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Pattern (n : Nat) := Fin n → Bool
abbrev EdgeVector (d : Nat) := Fin d → ℝ
abbrev Vertex (n : Nat) := Fin (2 * n - 2)

def folded (n : Nat) : Finset (Pattern n) :=
  Finset.univ.filter fun x => ∀ i, i.val = 0 → x i = true

structure Tree (n d : Nat) where
  leaf : Fin n ↪ Vertex n
  endpoint : Fin d → Vertex n × Vertex n

variable {n d : Nat}

def Adjacent (tree : Tree n d) (mask : Finset (Fin d)) (v w : Vertex n) : Prop :=
  ∃ e ∈ mask, tree.endpoint e = (v, w) ∨ tree.endpoint e = (w, v)

def Connected (tree : Tree n d) (mask : Finset (Fin d)) (v w : Vertex n) : Prop :=
  Relation.ReflTransGen (Adjacent tree mask) v w

def Binary (tree : Tree n d) : Prop :=
  3 ≤ n ∧ d = 2 * n - 3 ∧
  (∀ v w, Connected tree Finset.univ v w) ∧
  (∀ e, ¬ Connected tree (Finset.univ.erase e) (tree.endpoint e).1 (tree.endpoint e).2) ∧
  (∀ v,
    (Finset.univ.filter fun e => (tree.endpoint e).1 = v ∨ (tree.endpoint e).2 = v).card =
    if v ∈ Set.range tree.leaf then 1 else 3)

def Feasible (u : EdgeVector d) : Prop :=
  ∀ e, 0 ≤ u e ∧ u e ≤ 1

def Interior (u : EdgeVector d) : Prop :=
  ∀ e, 0 < u e ∧ u e < 1

def SameTree (T S : Tree n d) (perm : Fin d ≃ Fin d) : Prop :=
  ∃ iso : Vertex n ≃ Vertex n,
    (∀ i, iso (T.leaf i) = S.leaf i) ∧
      ∀ e,
        let a := iso (T.endpoint e).1
        let b := iso (T.endpoint e).2
        S.endpoint (perm e) = (a, b) ∨ S.endpoint (perm e) = (b, a)

def transition (u : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + u) / 2 else (1 - u) / 2

def probability (T : Tree n d) (u : EdgeVector d) (x : Pattern n) : ℝ :=
  ∑ s ∈ (Finset.univ.filter fun s : Vertex n → Bool => ∀ i, s (T.leaf i) = x i),
    ∏ e : Fin d, transition (u e) (s (T.endpoint e).1) (s (T.endpoint e).2)

def DataLaw (r : Pattern n → ℝ) : Prop :=
  (∀ x ∈ folded n, 0 ≤ r x) ∧ ∑ x ∈ folded n, r x = 1

def diffNorm (r q : Pattern n → ℝ) : ℝ :=
  ∑ x ∈ folded n, |r x - q x|

def entropyLoss (r q : Pattern n → ℝ) : ℝ :=
  ∑ x ∈ ((folded n).filter fun x => 0 < r x), r x * Real.log (r x / q x)

def chiSquared (r q : Pattern n → ℝ) : ℝ :=
  (∑ x ∈ ((folded n).filter fun x => 0 < r x), (r x)^2 / q x) - 1

def PositiveOn (r q : Pattern n → ℝ) : Prop :=
  ∀ x ∈ folded n, 0 < r x → 0 < q x

def Competitive (r q p : Pattern n → ℝ) : Prop :=
  PositiveOn r p ∧ entropyLoss r p ≤ entropyLoss r q

theorem competitor_distance (r q p : Pattern n → ℝ)
    (data : DataLaw r) (reference : DataLaw q) (model : DataLaw p)
    (positive : ∀ x ∈ folded n, 0 < q x) (competitive : Competitive r q p)
    (s : ℝ) (slack : 0 < s ∧ 8 * chiSquared r q < s ^ 2) :
    diffNorm p q < s := by
  sorry

def correlation (p : Pattern n → ℝ) (i j : Fin n) : ℝ :=
  ∑ x ∈ folded n, (if x i = x j then 1 else -1) * p x

def Displays (tree : Tree n d) (a b c z : Fin n) : Prop :=
  ∃ e, let mask := Finset.univ.erase e
       Connected tree mask (tree.leaf a) (tree.leaf b) ∧
       Connected tree mask (tree.leaf c) (tree.leaf z) ∧
       ¬ Connected tree mask (tree.leaf a) (tree.leaf c)

def Localization (T : Tree n d) (t : EdgeVector d) (r : Pattern n → ℝ)
    (s G : ℝ) : Prop :=
  let q := probability T t
  let C := correlation q
  0 < s ∧ 8 * chiSquared r q < s ^ 2 ∧ s < G / 2 ∧
    (∀ i j, i ≠ j → G ≤ C i j) ∧
    ∀ a b c z, a ≠ b → a ≠ c → a ≠ z → b ≠ c → b ≠ z → c ≠ z →
      Displays T a b c z →
      C a c * C b z + 4 * s < C a b * C c z ∧
      C a z * C b c + 4 * s < C a b * C c z

def radius (s G : ℝ) : ℝ := 4 * s / G

theorem localize (T S : Tree n d) (treeT : Binary T) (treeS : Binary S)
    (t u : EdgeVector d) (reference : Interior t) (feasible : Feasible u)
    (r : Pattern n → ℝ) (data : DataLaw r) (s G : ℝ)
    (tests : Localization T t r s G)
    (comp : Competitive r (probability T t) (probability S u)) :
    ∃ perm : Fin d ≃ Fin d, SameTree T S perm ∧
      ∀ e, |u (perm e) - t e| < radius s G := by
  sorry

def objective (T : Tree n d) (r : Pattern n → ℝ) (u : EdgeVector d) : ℝ :=
  ∑ x ∈ ((folded n).filter fun x => 0 < r x), r x * Real.log (probability T u x)

def unit (i : Fin d) : EdgeVector d :=
  fun j => if i = j then 1 else 0

def gradient (f : EdgeVector d → ℝ) (u : EdgeVector d) : EdgeVector d :=
  fun i => (fderiv ℝ f u) (unit i)

def hessian (f : EdgeVector d → ℝ) (u : EdgeVector d) (i j : Fin d) : ℝ :=
  (fderiv ℝ (fun v => gradient f v i) u) (unit j)

def squaredNorm (v : EdgeVector d) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

def quadratic (A : Fin d → Fin d → ℝ) (v : EdgeVector d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, v i * A i j * v j

def InBox (t : EdgeVector d) (R : ℝ) (u : EdgeVector d) : Prop :=
  ∀ e, |u e - t e| ≤ R

def smoothness (d : Nat) (b : ℝ) : ℝ := 2 * d * b ^ 2

def drift (d : Nat) (b R : ℝ) : ℝ := 6 * (d : ℝ) ^ 2 * b ^ 3 * R

def BoundOnFactors (t : EdgeVector d) (R b : ℝ) : Prop :=
  ∀ e, R < t e ∧ t e + R < 1 ∧ 1 / (1 - t e - R) ≤ b

theorem bound_hessian (T : Tree n d) (tree : Binary T) (r : Pattern n → ℝ)
    (data : DataLaw r) (t u : EdgeVector d) (R b : ℝ) (radius_pos : 0 < R)
    (factors : BoundOnFactors t R b) (inBox : InBox t R u) (v : EdgeVector d) :
    |quadratic (hessian (objective T r) u) v| ≤ smoothness d b * squaredNorm v ∧
    |quadratic (fun i j => hessian (objective T r) u i j -
      hessian (objective T r) t i j) v| ≤ drift d b R * squaredNorm v := by
  sorry

def Passes (T : Tree n d) (t : EdgeVector d) (r : Pattern n → ℝ)
    (s G b μ : ℝ) : Prop :=
  Localization T t r s G ∧
  BoundOnFactors t (radius s G) b ∧ 0 < μ ∧
  ∀ v : EdgeVector d, v ≠ 0 →
    quadratic (hessian (objective T r) t) v <
      -(drift d b (radius s G) + μ) * squaredNorm v

def GloballyOptimal (T : Tree n d) (r : Pattern n → ℝ) (u : EdgeVector d) : Prop :=
  Interior u ∧
  ∀ S : Tree n d, Binary S → ∀ v : EdgeVector d, Feasible v →
    PositiveOn r (probability S v) → objective S r v ≤ objective T r u

theorem global_certificate (T : Tree n d) (tree : Binary T) (r : Pattern n → ℝ)
    (data : DataLaw r) (t : EdgeVector d) (s G b μ : ℝ)
    (certificate : Passes T t r s G b μ) :
    ∃ u : EdgeVector d, GloballyOptimal T r u ∧
      (∀ e, |u e - t e| < radius s G) ∧
      (∀ S : Tree n d, Binary S → ∀ v : EdgeVector d, Feasible v →
        PositiveOn r (probability S v) → objective S r v = objective T r u →
        ∃ perm : Fin d ≃ Fin d, SameTree T S perm ∧ ∀ e, v (perm e) = u e) ∧
      ∀ x, InBox t (radius s G) x →
        0 ≤ objective T r u - objective T r x ∧
        objective T r u - objective T r x ≤
          squaredNorm (gradient (objective T r) x) / (2 * μ) := by
  sorry

def project (t : EdgeVector d) (R : ℝ) (x : EdgeVector d) : EdgeVector d :=
  fun e => max (t e - R) (min (t e + R) (x e))

theorem rounded_iteration (T : Tree n d) (tree : Binary T) (r : Pattern n → ℝ)
    (data : DataLaw r) (t u : EdgeVector d) (s G b μ h : ℝ)
    (certificate : Passes T t r s G b μ) (optimal : GloballyOptimal T r u)
    (mesh : 0 ≤ h) (iterates : Nat → EdgeVector d) (start : iterates 0 = t)
    (feasible : ∀ k, InBox t (radius s G) (iterates k))
    (step : ∀ k e,
      |iterates (k + 1) e -
        project t (radius s G) (fun i => iterates k i +
          gradient (objective T r) (iterates k) i / smoothness d b) e| ≤ h)
    (k : Nat) :
    let a := 1 - μ / smoothness d b
    Real.sqrt (squaredNorm (iterates k - u)) ≤
      (d : ℝ) * radius s G * a ^ k + (d : ℝ) * h * (1 - a ^ k) / (1 - a) := by
  sorry

theorem open_class (T : Tree n d) (tree : Binary T) (exact : EdgeVector d)
    (interior : Interior exact) :
    ∃ threshold : ℝ, 0 < threshold ∧
      ∃ t : Fin d → ℚ, ∃ s G b μ : ℚ,
        ∀ r : Pattern n → ℝ, DataLaw r →
          diffNorm r (probability T exact) < threshold →
          Passes T (fun e => (t e : ℝ)) r s G b μ := by
  sorry

end CFNCertificateChallenge
