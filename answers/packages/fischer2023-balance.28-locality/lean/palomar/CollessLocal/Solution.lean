module
public import CollessLocal.Results
public noncomputable section

namespace CollessLocalChallenge
open CollessLocal Finset

theorem comb_statistics (d i : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) :
    leaves (comb d i) = 1+i*(d-1) ∧
    size f (comb d i) = (leaves (comb d i):ℝ)*f 0 + (i:ℝ)*f d :=
  CollessLocal.comb_statistics d i hd f

theorem parent_defect (D : Dissim) (f : ℕ → ℝ) (r : ℕ) (i : Fin r)
    (s : Fin r → Tree) (t u : Tree) :
    defect D f (.wrap r i s .hole) t u =
      D (List.ofFn fun j => size f (Function.update s i u j)) -
      D (List.ofFn fun j => size f (Function.update s i t j)) :=
  CollessLocal.parent_defect D f r i s t u

theorem duplicate_test (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hl : locality A D f) : homogeneous A f :=
  CollessLocal.duplicate_test A D f ha hd hl

theorem size_substitution (f : ℕ → ℝ) (ctx : Context) (t u : Tree)
    (h : size f t = size f u) : size f (fill ctx t) = size f (fill ctx u) :=
  CollessLocal.size_substitution f ctx t u h

theorem leaf_size_formula (A : Set ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ d ∈ A, f d = ((d:ℝ)-1)*c) (t : Tree) (ht : good A t) :
    size f t = (leaves t:ℝ)*f 0 + ((leaves t:ℝ)-1)*c :=
  CollessLocal.leaf_size_formula A f c hf t ht

theorem homogeneous_local (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (hh : homogeneous A f) : locality A D f :=
  CollessLocal.homogeneous_local A D f hh

theorem comb_ratio (A : Set ℕ) (f : ℕ → ℝ) (hh : homogeneous A f)
    (p q : ℕ) (hp : p ∈ A) (hq : q ∈ A) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) :
    ((q:ℝ)-1)*f p = ((p:ℝ)-1)*f q :=
  CollessLocal.comb_ratio A f hh p q hp hq hp2 hq2

theorem locality_iff (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hf : ∀ d, 0 ≤ f d) :
    locality A D f ↔ proportional A f :=
  CollessLocal.locality_iff A D f ha hd hf

theorem graft_unsound (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ) (hd : faithful D)
    (ha : degrees A) (hl : locality A D f) (p q : ℕ)
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : ¬ sound A D f :=
  CollessLocal.graft_unsound A D f hd ha hl p q hp hq hne

theorem pure_arity (r : ℕ) (hr : 2 ≤ r) (D : Dissim) (hd : faithful D)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    locality {r} D f ∧ (sound {r} D f ↔ 0 < f 0 + f r / ((r:ℝ)-1)) :=
  CollessLocal.pure_arity r hr D hd f hf

theorem first_bounds (D : Dissim) (hd : faithful D) (f : ℕ → ℝ)
    (hf : ∀ d, 0 ≤ f d) (k : ℕ) (hk : firstMismatch f k) :
    (∀ n ≤ k, ¬hasViolation D f n) ∧ hasViolation D f (2*k) :=
  CollessLocal.first_bounds D hd f hf k hk

theorem first_standard (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (k : ℕ)
    (hk : firstMismatch f k) :
    ∀ D ∈ [mdm,sampleVar,sampleSD], hasViolation D f (k+1) ∧
      ∀ n < k+1, ¬hasViolation D f n :=
  CollessLocal.first_standard f hf k hk

theorem first_discrete (k : ℕ) (hk : 3 ≤ k) :
    hasViolation discreteD (stepWeight k) (2*k) ∧
      ∀ n < 2*k, ¬hasViolation discreteD (stepWeight k) n :=
  CollessLocal.first_discrete k hk

theorem variance_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    sampleVar (List.ofFn (Function.update x i (x i+δ))) - sampleVar (List.ofFn x) =
    (2*δ*(x i - mean (List.ofFn x)))/((d:ℝ)-1) + δ^2/d :=
  CollessLocal.variance_update d hd x i δ

theorem lipschitz_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    let a := List.ofFn x
    let b := List.ofFn (Function.update x i (x i+δ))
    |mdm b-mdm a| ≤ |δ|/d ∧ |sampleSD b-sampleSD a| ≤ |δ|/Real.sqrt d :=
  CollessLocal.lipschitz_update d hd x i δ

theorem path_formula (r h : ℕ) (hr : 2 ≤ r) (f : ℕ → ℝ) (t u : Tree)
    (hx : f 0 ≤ size f t) (hδ : size f t ≤ size f u)
    (hα : 0 ≤ f r + ((r:ℝ)-1)*f 0) :
    let δ := size f u - size f t
    let α := f r + ((r:ℝ)-1)*f 0
    let ctx := path r (Nat.zero_lt_of_lt (show 1 < r from hr)) h
    defect mdm f ctx t u = h*δ/r ∧
      defect sampleSD f ctx t u = h*δ/Real.sqrt r ∧
      defect sampleVar f ctx t u =
        (h*(2*δ*(size f t-f 0)+δ^2)+α*δ*h*((h:ℝ)-1))/r :=
  CollessLocal.path_formula r h hr f t u hx hδ hα

theorem growth_upper (A : Set ℕ) (ha : degrees A) (haFin : A.Finite)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (t u : Tree)
    (ht : good A t) (hu : good A u) (he : leaves t = leaves u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (∀ x ∈ properDefects A mdm f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleSD f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleVar f t u n, x ≤ K*(n:ℝ)^2) :=
  CollessLocal.growth_upper A ha haFin f hf t u ht hu he

end CollessLocalChallenge
