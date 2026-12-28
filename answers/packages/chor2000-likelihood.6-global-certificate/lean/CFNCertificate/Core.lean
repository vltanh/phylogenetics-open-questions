module

public import Mathlib

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CFNCertificate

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

def project (t : EdgeVector d) (R : ℝ) (x : EdgeVector d) : EdgeVector d :=
  fun e => max (t e - R) (min (t e + R) (x e))

end CFNCertificate
