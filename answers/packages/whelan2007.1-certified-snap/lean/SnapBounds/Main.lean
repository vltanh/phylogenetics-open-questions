import Mathlib

/-! Draft targets for exact larger-radius SNAP optimization. -/

noncomputable section

namespace SnapBounds

-- BEGIN SHARED DEFINITIONS

abbrev Rows (S X : Type*) := S → X → ℝ

def Dominated {S X : Type*} (v w : Rows S X) : Prop :=
  ∀ s x, v s x ≤ w s x

def Nonnegative {S X : Type*} (v : Rows S X) : Prop :=
  ∀ s x, 0 ≤ v s x

def Covers {S X : Type*} (retained full : Set (Rows S X)) : Prop :=
  retained ⊆ full ∧ ∀ v ∈ full, ∃ w ∈ retained, Dominated v w

def propagate {S X : Type*} [Fintype X] (kernel : X → X → ℝ) (v : Rows S X) :
    Rows S X := fun s x => ∑ y, kernel x y * v s y

def turn {S X : Type*} (a b : Rows S X) : Rows S X :=
  fun s x => a s x * b s x

def blockValue {S X : Type*} [Fintype X] (sites : Finset S) (root : X → ℝ) (v : Rows S X) :
    ℝ := ∏ s ∈ sites, ∑ x, root x * v s x

def joins {S X : Type*} (left right : Set (Rows S X)) : Set (Rows S X) :=
  {v | ∃ a ∈ left, ∃ b ∈ right, v = turn a b}

def propagated {S X : Type*} [Fintype X]
    (kernels : Set (X → X → ℝ)) (inputs : Set (Rows S X)) : Set (Rows S X) :=
  {v | ∃ k ∈ kernels, ∃ b ∈ inputs, v = propagate k b}

def siteLikelihood {S Θ : Type*} (sites : Finset S) (ell : S → Θ → ℝ) (theta : Θ) : ℝ :=
  ∏ s ∈ sites, ell s theta

def expectation {Ω : Type*} [Fintype Ω] (mass random : Ω → ℝ) : ℝ :=
  ∑ x, mass x * random x

def indicator {Ω : Type*} (event : Ω → Prop) (x : Ω) : ℝ :=
  by
    classical
    exact if event x then 1 else 0

def fullSuccess {Ω I : Type*} [Fintype Ω] [Fintype I]
    (mass : Ω → ℝ) (fails : I → Ω → Prop) : ℝ :=
  expectation mass (indicator (fun x => ∀ i, ¬ fails i x))

def pairMass {Ω I : Type*} [Fintype Ω]
    (mass : Ω → ℝ) (fails : I → Ω → Prop) (i j : I) : ℝ :=
  expectation mass (indicator (fun x => fails i x ∧ fails j x))

def cappedMoment {I : Type*} [Fintype I] (w : I → ℝ) (cap : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * cap i j

/-- A core is rooted next to the designated port 0, which is implicit. -/
inductive Core where
  | tip (label : ℕ)
  | branch (left right : Core)
  deriving DecidableEq

def arms : Core → List ℕ
  | .tip i => [i]
  | .branch a b => arms a ++ arms b

def stems : Core → List (List ℕ)
  | .tip _ => []
  | .branch a b => arms (.branch a b) :: (stems a ++ stems b)

def OddResolvingEdges (marked : Finset ℕ) (tree : Core) : ℕ :=
  (((stems tree).drop 1).filter fun edge =>
    decide ((edge.toFinset ∩ marked).card % 2 = 1)).length

def HasPorts (d : ℕ) (tree : Core) : Prop :=
  (0 :: arms tree).Nodup ∧ (0 :: arms tree).toFinset = Finset.range d

def MaximumOdd (d r : ℕ) : ℕ :=
  if r = 0 then 0 else d - 2 - r / 2

def LocalOptimum {Θ : Type*} (score : Θ → ℝ) (neighbors : Θ → Set Θ) (θ : Θ) : Prop :=
  ∀ other ∈ neighbors θ, score other ≤ score θ

-- END SHARED DEFINITIONS

theorem propagate_monotonicity {S X : Type*} [Fintype X]
    (k : X → X → ℝ) (nonnegative : ∀ x y, 0 ≤ k x y)
    (v w : Rows S X) (dom : Dominated v w) :
    Dominated (propagate k v) (propagate k w) := by
  sorry

theorem pareto_join_covers {S X : Type*}
    (left right keptLeft keptRight : Set (Rows S X))
    (leftCovers : Covers keptLeft left) (rightCovers : Covers keptRight right)
    (leftPos : ∀ a ∈ left, Nonnegative a) (rightPos : ∀ b ∈ right, Nonnegative b) :
    Covers (joins keptLeft keptRight) (joins left right) := by
  sorry

theorem pareto_propagate_covers {S X : Type*} [Fintype X]
    (K : Set (X → X → ℝ)) (positive : ∀ k ∈ K, ∀ x y, 0 ≤ k x y)
    (retained full : Set (Rows S X)) (covers : Covers retained full) :
    Covers (propagated K retained) (propagated K full) := by
  sorry

theorem retained_block_root_exact {S X : Type*} [Fintype X]
    (sites : Finset S) (root : X → ℝ) (rootPos : ∀ x, 0 ≤ root x)
    (retained full : Set (Rows S X)) (covers : Covers retained full)
    (pos : ∀ v ∈ full, Nonnegative v) (cap : ℝ) :
    (∀ v ∈ retained, blockValue sites root v ≤ cap) ↔
      (∀ v ∈ full, blockValue sites root v ≤ cap) := by
  sorry

theorem block_profile_cap {S Θ J : Type*} [Fintype J]
    (blocks : J → Finset S) (ell : S → Θ → ℝ) (θ : Θ)
    (positive : ∀ s, 0 ≤ ell s θ) (caps : J → ℝ)
    (valid : ∀ j, siteLikelihood (blocks j) ell θ ≤ caps j) :
    (∏ j, siteLikelihood (blocks j) ell θ) ≤ ∏ j, caps j := by
  sorry

theorem merge_two_blocks {S Θ : Type*} [DecidableEq S]
    (A B : Finset S) (disjoint : Disjoint A B) (ell : S → Θ → ℝ)
    (C : Set Θ) (boundA boundB : ℝ)
    (positive : ∀ θ ∈ C, ∀ s, 0 ≤ ell s θ)
    (leftValid : ∀ θ ∈ C, siteLikelihood A ell θ ≤ boundA)
    (rightValid : ∀ θ ∈ C, siteLikelihood B ell θ ≤ boundB) :
    ∀ θ ∈ C, siteLikelihood (A ∪ B) ell θ ≤ boundA * boundB := by
  sorry

/-- The cap on diagonal entries may be the exact individual failure mass. -/
theorem weighted_failures_upper {Ω I : Type*} [Fintype Ω] [Fintype I]
    (mass : Ω → ℝ) (massPos : ∀ x, 0 ≤ mass x) (massOne : (∑ x, mass x) = 1)
    (fails : I → Ω → Prop) (weight : I → ℝ) (wPos : ∀ i, 0 ≤ weight i)
    (upper : I → I → ℝ) (pairCap : ∀ i j, pairMass mass fails i j ≤ upper i j)
    (denomPos : 0 < cappedMoment weight upper) :
    fullSuccess mass fails ≤ 1 -
      (∑ i, weight i * pairMass mass fails i i)^2 / cappedMoment weight upper := by
  sorry

/-- The pair path-length endpoint is the special case with two marked arms. -/
theorem odd_resolving_edge_extrema (d : ℕ) (large : 3 ≤ d)
    (marked : Finset ℕ) (subset : marked ⊆ Finset.range d) (even : Even marked.card) :
    (∀ t : Core, HasPorts d t → OddResolvingEdges marked t ≤ MaximumOdd d marked.card) ∧
    (∃ t : Core, HasPorts d t ∧ OddResolvingEdges marked t = 0) ∧
    (∃ t : Core, HasPorts d t ∧ OddResolvingEdges marked t = MaximumOdd d marked.card) := by
  sorry

/-- The site hypothesis comes from the edgewise transition coupling. -/
theorem compact_likelihood_lipschitz {S E : Type*} [Fintype E]
    (sites : Finset S) (ell : S → (E → ℝ) → ℝ) (θ η : E → ℝ)
    (rate : ℝ)
    (rangeT : ∀ s ∈ sites, 0 ≤ ell s θ ∧ ell s θ ≤ 1)
    (rangeH : ∀ s ∈ sites, 0 ≤ ell s η ∧ ell s η ≤ 1)
    (perSite : ∀ s ∈ sites, |ell s θ - ell s η| ≤ rate * (∑ e, |θ e - η e|)) :
    |siteLikelihood sites ell θ - siteLikelihood sites ell η| ≤
      (sites.card : ℝ) * rate * (∑ e, |θ e - η e|) := by
  sorry

theorem incumbent_frontier_certificate {Θ : Type*}
    (feasible : Set Θ) (L : Θ → ℝ) (incumbent : Θ) (inside : incumbent ∈ feasible)
    (frontier : Set (Set Θ)) (upper : ℝ)
    (cover : ∀ θ ∈ feasible, L incumbent < L θ → ∃ box ∈ frontier, θ ∈ box)
    (cap : ∀ box ∈ frontier, ∀ θ ∈ box, L θ ≤ upper) :
    ∀ θ ∈ feasible, L θ ≤ max (L incumbent) upper := by
  sorry

theorem local_optima_under_radius {Θ : Type*} (score : Θ → ℝ)
    (small large : Θ → Set Θ) (nested : ∀ θ, small θ ⊆ large θ) (θ : Θ)
    (locallyBest : LocalOptimum score large θ) :
    LocalOptimum score small θ := by
  sorry

end SnapBounds
