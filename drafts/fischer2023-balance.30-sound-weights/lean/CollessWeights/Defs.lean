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
