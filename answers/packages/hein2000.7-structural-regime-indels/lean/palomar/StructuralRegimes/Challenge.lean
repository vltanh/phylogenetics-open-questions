module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace StructuralRegimes

abbrev Mark (c a : ℕ) := Fin c × Fin a
abbrev Word (c a : ℕ) := List (Mark c a)

def positiveDistribution {A : Type} [Fintype A] (f : A → ℝ) : Prop :=
  (∀ x, 0 < f x) ∧ ∑ x, f x = 1

structure Model (c a : ℕ) where
  category : Fin c → ℝ
  category_dist : positiveDistribution category
  next : Fin c → Fin c → ℝ
  next_dist : ∀ k, positiveDistribution (next k)
  stationary : ∀ h, ∑ k, category k * next k h = category h
  emission : Fin c → Fin a → ℝ
  emission_dist : ∀ k, positiveDistribution (emission k)
  substitution : Fin c → Fin a → Fin a → ℝ
  subst_offdiag : ∀ k x y, x ≠ y → 0 ≤ substitution k x y
  subst_rows : ∀ k x, ∑ y, substitution k x y = 0
  subst_balance : ∀ k x y,
    emission k x * substitution k x y = emission k y * substitution k y x
  death : Fin c → ℝ
  death_pos : ∀ k, 0 < death k
  switch : ℝ
  switch_nonneg : 0 ≤ switch
  lengthLaw : ℕ → ℝ
  length_pos : ∀ n, 0 < lengthLaw n
  length_dist : HasSum lengthLaw 1
  finite_mean : Summable (fun n : ℕ => (n : ℝ) * lengthLaw n)
  ratio_bounded : ∃ D : ℝ, ∀ n, lengthLaw (n + 1) / lengthLaw n ≤ D

variable {c a : ℕ}

def chainMass (m : Model c a) : Option (Fin c) → Word c a → ℝ
  | _, [] => 1
  | prev, site :: tail =>
    (match prev with | none => m.category site.1 | some k => m.next k site.1) *
      m.emission site.1 site.2 * chainMass m (some site.1) tail

def wordMass (m : Model c a) (x : Word c a) : ℝ :=
  m.lengthLaw x.length * chainMass m none x

def insert (x : Word c a) (j : ℕ) (u : Mark c a) : Word c a :=
  x.take j ++ u :: x.drop j

def remove (x : Word c a) (j : ℕ) : Word c a :=
  x.take j ++ x.drop (j + 1)

noncomputable def bridge (m : Model c a) (x : Word c a) (j : ℕ) (k : Fin c) : ℝ :=
  let left := if j = 0 then none else (x[j - 1]?).map Prod.fst
  let right := (x[j]?).map Prod.fst
  match left, right with
  | none, none => m.category k
  | none, some b => m.category k * m.next k b / m.category b
  | some b, none => m.next b k
  | some b, some h => m.next b k * m.next k h / m.next b h

noncomputable def birth (m : Model c a) (x : Word c a) (j : ℕ) (u : Mark c a) : ℝ :=
  (m.lengthLaw (x.length + 1) / m.lengthLaw x.length) *
    m.death u.1 * bridge m x j u.1 * m.emission u.1 u.2

noncomputable def switchProb (m : Model c a) (x : Word c a) (j : ℕ) (k : Fin c)
    (r : Fin a) : ℝ :=
  let u := fun b : Fin c => bridge m (remove x j) j b * m.emission b r
  u k / ∑ b, u b

noncomputable def eventRates (m : Model c a) (x : Word c a) :
    List (Word c a × ℝ) := by
  classical
  exact
    ((List.range (x.length + 1)).flatMap fun j =>
      (Finset.univ : Finset (Mark c a)).toList.map fun u => (insert x j u, birth m x j u)) ++
    ((List.range x.length).flatMap fun j =>
      match x[j]? with
      | none => []
      | some u =>
        [(remove x j, m.death u.1)] ++
        ((Finset.univ : Finset (Fin a)).toList.filter (fun r => r != u.2)).map
          (fun r => (insert (remove x j) j (u.1, r), m.substitution u.1 u.2 r)) ++
        ((Finset.univ : Finset (Fin c)).toList.filter (fun k => k != u.1)).map
          (fun k => (insert (remove x j) j (k, u.2), m.switch * switchProb m x j k u.2)))

noncomputable def departure (m : Model c a) (x : Word c a) : ℝ :=
  ((eventRates m x).map Prod.snd).sum

noncomputable def generator (m : Model c a) (x y : Word c a) : ℝ :=
  if x = y then -departure m x
  else ((eventRates m x).map fun e => if e.1 = y then e.2 else 0).sum

def wordsAtLength (c a n : ℕ) : Finset (Word c a) :=
  (Finset.univ : Finset (Fin n → Mark c a)).image List.ofFn

def wordsThrough (c a M : ℕ) : Finset (Word c a) :=
  (Finset.range (M + 1)).biUnion (wordsAtLength c a)

abbrev Retained (c a M : ℕ) := ↥(wordsThrough c a M)

noncomputable def cutMatrix (m : Model c a) (M : ℕ) :
    Matrix (Retained c a M) (Retained c a M) ℝ :=
  fun u v => generator m u.1 v.1

noncomputable def cutKernel (m : Model c a) (M : ℕ) (t : ℝ) : Word c a → Word c a → ℝ :=
  let matrix : Matrix (Retained c a M) (Retained c a M) ℝ :=
    ∑' k : ℕ, (1 / (k.factorial : ℝ)) • (t • cutMatrix m M) ^ k
  fun x y =>
    if hx : x ∈ wordsThrough c a M then
      if hy : y ∈ wordsThrough c a M then matrix ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else 0

noncomputable def kernel (m : Model c a) (t : ℝ) (x y : Word c a) : ℝ :=
  ⨆ M : ℕ, cutKernel m M t x y

structure Phylogeny (V : Type) where
  root : V
  parent : V → V
  depth : V → ℕ
  root_parent : parent root = root
  parent_lower : ∀ v, v ≠ root → depth (parent v) < depth v
  time : V → ℝ
  time_nonneg : ∀ v, 0 ≤ time v

noncomputable def edgeSet {V : Type} [Fintype V] (tree : Phylogeny V) : Finset V :=
  open Classical in Finset.univ.filter (· ≠ tree.root)

noncomputable def totalTime {V : Type} [Fintype V] (tree : Phylogeny V) : ℝ :=
  ∑ v ∈ edgeSet tree, tree.time v

def IsLeaf {V : Type} (tree : Phylogeny V) (v : V) : Prop :=
  ∀ u, u ≠ tree.root → tree.parent u ≠ v

noncomputable def treeFactor {V : Type} [Fintype V]
    (m : Model c a) (tree : Phylogeny V)
    (K : ℝ → Word c a → Word c a → ℝ) (obs : V → List (Fin a)) (w : V → Word c a) : ℝ :=
  open Classical in
  if ∀ v, IsLeaf tree v → (w v).map Prod.snd = obs v then
    wordMass m (w tree.root) * ∏ v ∈ edgeSet tree, K (tree.time v) (w (tree.parent v)) (w v)
  else 0

noncomputable def likelihood {V : Type} [Fintype V]
    (m : Model c a) (tree : Phylogeny V) (obs : V → List (Fin a)) : ℝ :=
  ∑' w : V → Word c a, treeFactor m tree (kernel m) obs w

noncomputable def killedLikelihood {V : Type} [Fintype V]
    (m : Model c a) (tree : Phylogeny V) (obs : V → List (Fin a)) (M : ℕ) : ℝ := by
  classical
  exact ∑ w : V → Retained c a M, treeFactor m tree (cutKernel m M) obs (fun v => (w v).1)

noncomputable def flux (m : Model c a) (M : ℕ) : ℝ :=
  (M + 1 : ℝ) * m.lengthLaw (M + 1) * ∑ k, m.category k * m.death k

noncomputable def bound {V : Type} [Fintype V]
    (m : Model c a) (tree : Phylogeny V) (M : ℕ) : ℝ :=
  (∑' n : ℕ, m.lengthLaw (M + 1 + n)) + totalTime tree * flux m M


noncomputable def children {V : Type} [Fintype V] (tree : Phylogeny V) (v : V) : Finset V :=
  open Classical in (edgeSet tree).filter (fun u => tree.parent u = v)

noncomputable def leafMessage (x : Word c a) (target : List (Fin a)) : ℝ :=
  if x.map Prod.snd = target then 1 else 0

noncomputable def pruneMessage {V : Type} [Fintype V]
    (m : Model c a) (tree : Phylogeny V) (obs : V → List (Fin a)) (M : ℕ) :
    ℕ → V → Word c a → ℝ
  | 0, v, x => open Classical in if IsLeaf tree v then leafMessage x (obs v) else 0
  | k + 1, v, x => open Classical in
    if IsLeaf tree v then leafMessage x (obs v)
    else ∏ u ∈ children tree v, ∑ y ∈ wordsThrough c a M,
      cutKernel m M (tree.time u) x y * pruneMessage m tree obs M k u y

noncomputable def prunedLikelihood {V : Type} [Fintype V]
    (m : Model c a) (tree : Phylogeny V) (obs : V → List (Fin a)) (M : ℕ) : ℝ :=
  ∑ x ∈ wordsThrough c a M,
    wordMass m x * pruneMessage m tree obs M (Fintype.card V) tree.root x

end StructuralRegimes

namespace StructuralRegimesChallenge

open StructuralRegimes

variable {c a : ℕ}

/-- Equation (1), equilibrium length normalization. -/
theorem length_mass (m : Model c a) (n : ℕ) :
    (∑ x ∈ wordsAtLength c a n, wordMass m x) = m.lengthLaw n := by
  sorry

/-- Equations (1)–(2), insertion and reverse deletion balance. -/
theorem birth_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (hj : j ≤ x.length) (u : Mark c a) :
    wordMass m x * birth m x j u = wordMass m (insert x j u) * m.death u.1 := by
  sorry

/-- Equation (3), local category resampling balance. -/
theorem switch_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (u : Mark c a) (hu : x[j]? = some u) (k : Fin c) :
    let y := insert (remove x j) j (k, u.2)
    wordMass m x * m.switch * switchProb m x j k u.2 =
      wordMass m y * m.switch * switchProb m y j u.1 u.2 := by
  sorry

/-- Equation (3), local category law normalization. -/
theorem switch_normalized (m : Model c a) (x : Word c a) (j : ℕ) (r : Fin a) :
    positiveDistribution (fun k => switchProb m x j k r) := by
  sorry

/-- Theorem 1, single-site substitution balance. -/
theorem substitution_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (u : Mark c a) (hu : x[j]? = some u) (b : Fin a) :
    let y := insert (remove x j) j (u.1,b)
    wordMass m x * m.substitution u.1 u.2 b =
      wordMass m y * m.substitution u.1 b u.2 := by
  sorry

/-- Theorem 1, geometric one-category birth rate. -/
theorem tkf_birth {a : ℕ} (m : Model 1 a) (rho : ℝ)
    (hrho : 0 < rho ∧ rho < 1)
    (hgeom : ∀ n, m.lengthLaw n = (1 - rho) * rho ^ n)
    (x : Word 1 a) (j : ℕ) (hj : j ≤ x.length) (u : Mark 1 a) :
    birth m x j u = rho * m.death u.1 * m.emission u.1 u.2 := by
  sorry

/-- Section 2, exact birth-rate contrast between homogeneous interiors. -/
theorem regional_birth_contrast {a : ℕ} (m : Model 2 a) (p : ℝ)
    (hp : 1 / 2 < p ∧ p < 1)
    (h00 : m.next 0 0 = p) (h11 : m.next 1 1 = p)
    (h01 : m.next 0 1 = 1 - p) (h10 : m.next 1 0 = 1 - p)
    (x y : Word 2 a) (j : ℕ) (hj : 0 < j) (hlen : x.length = y.length)
    (hxl : (x[j - 1]?).map Prod.fst = some 0) (hxr : (x[j]?).map Prod.fst = some 0)
    (hyl : (y[j - 1]?).map Prod.fst = some 1) (hyr : (y[j]?).map Prod.fst = some 1) :
    (∑ u : Mark 2 a, birth m x j u) - (∑ u : Mark 2 a, birth m y j u) =
      (m.lengthLaw (x.length + 1) / m.lengthLaw x.length) *
        (m.death 0 - m.death 1) * (2 * p - 1) / p := by
  sorry

/-- Theorem 2, marked stationary reverse deletion flow across the cutoff. -/
theorem reverse_crossing_flux (m : Model c a) (M : ℕ) :
    (∑ x ∈ wordsAtLength c a (M+1), wordMass m x *
      (x.map (fun u => m.death u.1)).sum) = flux m M := by
  sorry

/-- Theorem 2, convergence of the root tail and flux bound. -/
theorem error_vanishes {V : Type} [Fintype V] (m : Model c a) (tree : Phylogeny V) :
    Tendsto (bound m tree) atTop (𝓝 0) := by
  sorry

end StructuralRegimesChallenge
