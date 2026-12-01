module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CollessWeights

/-- Ordered child positions represent an unordered tree via Iso. Tree, Iso,
Valid, FullySymmetric, fsize, index and Sound adapt the definitions in the
catalogue's mir2018.2 package (Apache-2.0). -/
inductive Tree : Type
  | node (arity : ℕ) (child : Fin arity → Tree) : Tree

inductive Iso : Tree → Tree → Prop
  | node {m n : ℕ} {c : Fin m → Tree} {d : Fin n → Tree}
      (e : Fin m ≃ Fin n) (h : ∀ i, Iso (c i) (d (e i))) :
      Iso (.node m c) (.node n d)

def Valid : Tree → Prop
  | .node n c => (n = 0 ∨ 2 ≤ n) ∧ ∀ i, Valid (c i)

def FullySymmetric : Tree → Prop
  | .node _ c => (∀ i, FullySymmetric (c i)) ∧ ∀ i j, Iso (c i) (c j)

def leaves : Tree → ℕ
  | .node n c => if n = 0 then 1 else ∑ i, leaves (c i)

def fsize (f : ℕ → ℝ) : Tree → ℝ
  | .node n c => f n + ∑ i, fsize f (c i)

abbrev Dissimilarity := (n : ℕ) → (Fin n → ℝ) → ℝ

def Faithful (D : Dissimilarity) : Prop :=
  ∀ n, 1 ≤ n → ∀ x : Fin n → ℝ, 0 ≤ D n x ∧
    (D n x = 0 ↔ ∀ i j, x i = x j) ∧ ∀ e : Equiv.Perm (Fin n), D n (x ∘ e) = D n x

def index (D : Dissimilarity) (f : ℕ → ℝ) : Tree → ℝ
  | .node n c => if n = 0 then 0 else
      D n (fun i => fsize f (c i)) + ∑ i, index D f (c i)

def Sound (D : Dissimilarity) (f : ℕ → ℝ) : Prop :=
  ∀ T, Valid T → (index D f T = 0 ↔ FullySymmetric T)

def allowed (w : List ℕ) : Prop := ∀ d ∈ w, 2 ≤ d

def regular : List ℕ → Tree
  | [] => .node 0 Fin.elim0
  | d :: w => .node d (fun _ => regular w)

def profile (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: w => (if k = d then 1 else 0) + d * profile k w

def adjusted (f : ℕ → ℝ) (d : ℕ) := f d + ((d : ℝ)-1)*f 0

noncomputable def profileSize (f : ℕ → ℝ) (w : List ℕ) : ℝ := by
  classical
  exact f 0 + ∑ d ∈ w.toFinset, (profile d w : ℝ) * adjusted f d

/-- The first prime in the indexing convention used here is primeAt 1 = 2. -/
noncomputable def primeAt (d : ℕ) := Nat.nth Nat.Prime (d-1)

noncomputable def primeWeight (d : ℕ) : ℝ :=
  if 2 ≤ d then Real.log (primeAt d : ℝ) else 0

noncomputable def code : Tree → ℕ
  | .node d children =>
    (if 2 ≤ d then primeAt d else 1) * ∏ i, code (children i)

noncomputable def tower (p m d : ℕ) : ℝ :=
  (p : ℝ) ^ ((1 : ℝ)/(m : ℝ)^d)

def CombGrowth (f : ℕ → ℝ) : Prop :=
  ∀ k, 3 ≤ k → 0 < f k ∧ f k < f (k-1) + f 2

def comb : ℕ → Tree
  | 0 => .node 0 Fin.elim0
  | 1 => .node 0 Fin.elim0
  | n + 2 => .node 2 (fun i => if i = 0 then .node 0 Fin.elim0 else comb (n+1))

noncomputable def mdm : Dissimilarity := fun n x => by
  classical
  let xs := ((List.finRange n).map x).mergeSort (fun a b => decide (a ≤ b))
  let med := xs[n/2]?.getD 0
  exact (∑ i, |x i - med|)/(n : ℝ)

noncomputable def sampleVar : Dissimilarity := fun n x =>
  let mu := (∑ i, x i)/(n : ℝ)
  (∑ i, (x i - mu)^2)/((n : ℝ)-1)

noncomputable def sampleSD : Dissimilarity := fun n x => Real.sqrt (sampleVar n x)

def UniqueCombMax (D : Dissimilarity) (f : ℕ → ℝ) : Prop :=
  ∀ n, 2 ≤ n → ∀ T, Valid T → leaves T = n →
    index D f T ≤ index D f (comb n) ∧ (index D f T = index D f (comb n) ↔ Iso T (comb n))

def standard (D : Dissimilarity) : Prop := D = mdm ∨ D = sampleVar ∨ D = sampleSD

def commensurateOn (f : ℕ → ℝ) (A : Finset ℕ) : Prop :=
  ∃ b c : ℝ, ∃ z : ℕ → ℤ, ∀ a ∈ A, f a = b*((a:ℝ)-1) + c*(z a : ℝ)

end CollessWeights
-- END SHARED DEFINITIONS

namespace CollessWeightsChallenge
open CollessWeights

/-- Lemma 1, empty-word counts. -/
theorem profile_nil (k : ℕ) : profile k [] = 0 := by
  sorry

/-- Lemma 1, prefix degree counts. -/
theorem profile_cons (k d : ℕ) (w : List ℕ) :
    profile k (d::w) = (if k = d then 1 else 0) + d * profile k w := by
  sorry

/-- Lemma 1, decoding the internal profile. -/
theorem recover_profile (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (eqP : ∀ k, 2 ≤ k → profile k u = profile k v) : u = v := by
  sorry

/-- Section 2, affine leaf-coordinate elimination. -/
theorem adjusted_size (f : ℕ → ℝ) (w : List ℕ) (hw : allowed w) :
    fsize f (regular w) = profileSize f w := by
  sorry

/-- Section 2, exact exceptional hyperplanes. -/
theorem hyperplane_criterion (D : Dissimilarity) (hD : Faithful D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) : Sound D f ↔ ∀ u v, allowed u → allowed v →
      u ≠ v → profileSize f u ≠ profileSize f v := by
  sorry

/-- Theorem 2, prime product encodes log-size. -/
theorem code_is_size (T : Tree) (hT : Valid T) :
    Real.exp (fsize primeWeight T) = (code T : ℝ) := by
  sorry

/-- Theorem 2, linear-bit bound. -/
theorem code_bound (T : Tree) (hT : Valid T) :
    1 ≤ code T ∧ code T ≤ 2^(2*(leaves T - 1)) := by
  sorry

/-- Theorem 2, size separation. -/
theorem prime_gap (n : ℕ) (T U : Tree) (hT : Valid T) (hU : Valid U)
    (bt : leaves T ≤ n) (bu : leaves U ≤ n)
    (different : fsize primeWeight T ≠ fsize primeWeight U) :
    (1:ℝ)/2^(2*(n-1)) ≤ |fsize primeWeight T - fsize primeWeight U| := by
  sorry

/-- Theorem 2, prime-log soundness. -/
theorem prime_sound (D : Dissimilarity) (hD : Faithful D) : Sound D primeWeight := by
  sorry

/-- Theorem 3, bounded algebraic soundness. -/
theorem tower_sound (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : Faithful D) : Sound D (tower p m) := by
  sorry

/-- Theorem 3, explicit algebraic equation. -/
theorem tower_power (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    (tower p m d)^(m^d) = (p : ℝ) := by
  sorry

/-- Theorem 3, uniform boundedness. -/
theorem tower_bounds (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    1 < tower p m d ∧ tower p m d ≤ (p : ℝ) := by
  sorry

/-- Corollary 4, prime-log growth. -/
theorem prime_growth : CombGrowth primeWeight := by
  sorry

/-- Corollary 4, radical growth. -/
theorem tower_growth (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    CombGrowth (tower p m) := by
  sorry

/-- Mir, Rotger and Rosselló Theorem 18, unique maximizing comb. -/
theorem mir_theorem18 (D : Dissimilarity) (hD : standard D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hg : CombGrowth f) : UniqueCombMax D f := by
  sorry

/-- Corollary 4, prime-log comb maximum. -/
theorem prime_comb (D : Dissimilarity) (hD : standard D) : UniqueCombMax D primeWeight := by
  sorry

/-- Corollary 4, bounded algebraic comb maximum. -/
theorem tower_comb (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : standard D) : UniqueCombMax D (tower p m) := by
  sorry

/-- Theorem 5, a collision with equal leaf counts and degrees in the given alphabet. -/
theorem reciprocal_collision (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a)
    (hs : 1 < ∑ a ∈ A, (1:ℚ)/a) (f : ℕ → ℝ) (hf : commensurateOn f A) :
    ∃ u v : List ℕ, (∀ a ∈ u, a ∈ A) ∧ (∀ a ∈ v, a ∈ A) ∧
      u ≠ v ∧ u.prod = v.prod ∧ fsize f (regular u) = fsize f (regular v) := by
  sorry

/-- Theorem 5, zero-index obstruction. -/
theorem reciprocal_unsound (D : Dissimilarity) (hD : Faithful D)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a) (hs : 1 < ∑ a ∈ A, (1:ℚ)/a)
    (f : ℕ → ℝ) (hpos : ∀ k, 0 ≤ f k) (hf : commensurateOn f A) : ¬ Sound D f := by
  sorry

/-- Corollary 6, positive bases having a rational power. -/
theorem radical_unsound (r : ℝ) (hr : 0 < r) (t : ℕ) (ht : 1 ≤ t)
    (hq : ∃ q : ℚ, r^t = (q : ℝ)) (D : Dissimilarity) (hD : Faithful D) :
    ¬ Sound D (fun k => r^k) := by
  sorry

end CollessWeightsChallenge
