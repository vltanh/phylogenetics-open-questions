import Mathlib

/-! Definitions shared verbatim by the independent Palomar challenge.
These are finite sets, exact counts and finite measures, not a stochastic MSC
implementation. The proof files state the required exchangeability explicitly. -/

namespace CladeUncertaintyChallenge

open Finset

def Laminar {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ D ∈ H, ∀ E ∈ H, D ⊆ E ∨ E ⊆ D ∨ Disjoint D E

def hits {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (keep : Finset α → Bool) (a b : α) : Finset (Finset α) :=
  H.filter fun D => keep D = true ∧ a ∈ D ∧ b ∉ D

def contrast {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (keep : Finset α → Bool) (a b : α) : ℤ :=
  (hits H keep a b).card - (hits H keep b a).card

def outsideSelector {α : Type*} [DecidableEq α] (A C : Finset α)
    (D : Finset α) : Bool := decide (D \ A = C)

def cladeScore {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (A C : Finset α) (a b : α) : ℤ :=
  contrast H (outsideSelector A C) a b

/-- The original subset-indexed Theorem 6 expression, evaluated at one
gene tree's clade indicators rather than at population probabilities. -/
def invariantScore {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (A C : Finset α) (a b : α) : ℤ :=
  ∑ S ∈ (A \ {a, b}).powerset,
    ((if insert a S ∪ C ∈ H then (1 : ℤ) else 0) -
      (if insert b S ∪ C ∈ H then (1 : ℤ) else 0))

def swapSet {α : Type*} [DecidableEq α] (a b : α) (D : Finset α) : Finset α :=
  D.image (Equiv.swap a b)

def swapFamily {α : Type*} [DecidableEq α] (a b : α)
    (H : Finset (Finset α)) : Finset (Finset α) := H.image (swapSet a b)

def expand {ι α : Type*} [DecidableEq α] (blocks : ι → Finset α)
    (D : Finset ι) : Finset α := D.biUnion blocks

def expandedSelector {ι α : Type*} [DecidableEq α]
    (blocks : ι → Finset α) (A C : Finset α) (D : Finset ι) : Bool :=
  outsideSelector A C (expand blocks D)

def DisjointBlocks {ι α : Type*} [DecidableEq α] (blocks : ι → Finset α) : Prop :=
  ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)

def mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (z : Ω → ℤ) (r : ℤ) : ℝ :=
  ∑ ω, if z ω = r then p ω else 0

def firstMoment {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (z : Ω → ℤ) : ℝ :=
  ∑ ω, p ω * (z ω : ℝ)

def signed (a : ℤ) (s : Bool) : ℤ := if s then a else -a

def signMass {ι : Type*} [Fintype ι] (p : ι → ℤ → ℝ)
    (a : ι → ℤ) (s : ι → Bool) : ℝ := ∏ i, p i (signed (a i) (s i))

def tailRank {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (t : Ω → ℕ) (ω : Ω) : ℕ := (univ.filter fun ν => t ω ≤ t ν).card

def rejected {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (t : Ω → ℕ) (k : ℕ) : Finset Ω := univ.filter fun ω => tailRank t ω ≤ k

/-- One occurrence per labelled sign vector; duplicate totals are retained. -/
def signedSums : List ℤ → List ℤ
  | [] => [0]
  | a :: as => (signedSums as).map (fun s => a + s) ++
      (signedSums as).map (fun s => -a + s)

def occurrences (s : ℤ) : List ℤ → ℕ
  | [] => 0
  | x :: xs => (if x = s then 1 else 0) + occurrences s xs

/-- The recurrence used by the exact signed-sum dynamic program. -/
def ways : List ℤ → ℤ → ℕ
  | [], s => if s = 0 then 1 else 0
  | a :: as, s => ways as (s - a) + ways as (s + a)

def squareSum (xs : List ℤ) : ℤ := (xs.map fun x => x ^ 2).sum

def absoluteBudget (xs : List ℤ) : ℤ := (xs.map abs).sum

/-- The complete proper nontrivial clades of the rooted caterpillar
`(((a,b),c),d)`. Singleton clades and the full four-set are immaterial. -/
def caterpillar4 (a b c : Fin 4) : Finset (Finset (Fin 4)) := {{a, b}, {a, b, c}}

def IsCaterpillar4 (H : Finset (Finset (Fin 4))) : Prop :=
  ∃ a b c d : Fin 4, ({a, b, c, d} : Finset (Fin 4)) = univ ∧
    H = caterpillar4 a b c

def leftBase : Fin 3 → Finset (Finset (Fin 4))
  | 0 => caterpillar4 0 3 1
  | 1 => caterpillar4 0 1 2
  | 2 => caterpillar4 0 2 3

def rightBase : Fin 3 → Finset (Finset (Fin 4))
  | 0 => caterpillar4 0 1 3
  | 1 => caterpillar4 0 2 1
  | 2 => caterpillar4 0 3 2

def leftSample (i : Fin 3) (s : Bool) : Finset (Finset (Fin 4)) :=
  if s then swapFamily 0 2 (leftBase i) else leftBase i

def rightSample (i : Fin 3) (s : Bool) : Finset (Finset (Fin 4)) :=
  if s then swapFamily 0 2 (rightBase i) else rightBase i

def exampleScore (H : Finset (Finset (Fin 4))) : ℤ :=
  cladeScore H {0, 1, 2} {3} 0 2

def cladeCount (sample : Fin 3 → Bool → Finset (Finset (Fin 4)))
    (D : Finset (Fin 4)) : ℕ := ∑ i, ∑ s : Bool, if D ∈ sample i s then 1 else 0


variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {Ω : Type*} [Fintype Ω]

/-- Theorem 1: original invariant identity. -/
theorem invariant_eq_clade_score (H : Finset (Finset α)) (A C : Finset α)
    (a b : α) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (dis : Disjoint A C) :
    invariantScore H A C a b = cladeScore H A C a b := by
  sorry

/-- Theorem 1: selected clades form a chain. -/
theorem hit_chain (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α)
    (D E : Finset α) (hd : D ∈ hits H (outsideSelector A C) a b)
    (he : E ∈ hits H (outsideSelector A C) a b) : D ⊆ E ∨ E ⊆ D := by
  sorry

/-- Theorem 1: opposite chains cannot coexist. -/
theorem opposite_hits_impossible (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α)
    (D E : Finset α) (hd : D ∈ hits H (outsideSelector A C) a b)
    (he : E ∈ hits H (outsideSelector A C) b a) : False := by
  sorry

/-- Theorem 1: chain length bound. -/
theorem hit_count_bound (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    (hits H (outsideSelector A C) a b).card ≤ A.card - 1 := by
  sorry

/-- Theorem 1: signed score bound. -/
theorem clade_score_bound (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    |cladeScore H A C a b| ≤ ((A.card - 1 : ℕ) : ℤ) := by
  sorry

/-- Theorem 2: prefix neutrality. -/
theorem clade_score_prefix (P H : Finset (Finset α)) (A C : Finset α)
    (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A)
    (prefix : ∀ D ∈ P, D ⊆ A ∨ Disjoint D A) :
    cladeScore (P ∪ H) A C a b = cladeScore H A C a b := by
  sorry

/-- Theorem 2: expanded score bridge. -/
theorem expanded_contrast (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j) :
    cladeScore (H.image (expand blocks)) A C a b =
      contrast H (expandedSelector blocks A C) i j := by
  sorry

/-- Theorem 2: whole-block action. -/
theorem expanded_block_swap (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j)
    (hi : blocks i ⊆ A) (hj : blocks j ⊆ A) :
    cladeScore ((swapFamily i j H).image (expand blocks)) A C a b =
      -cladeScore (H.image (expand blocks)) A C a b := by
  sorry

/-- Theorem 2: one entering lineage. -/
theorem expanded_same_block_zero {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks i) :
    cladeScore (H.image (expand blocks)) A C a b = 0 := by
  sorry

/-- Theorem 3: symmetric finite block law. -/
theorem expanded_law_symmetric {ι α Ω : Type*} [DecidableEq ι] [DecidableEq α]
    [Fintype Ω] (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Ω → Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j)
    (hi : blocks i ⊆ A) (hj : blocks j ⊆ A)
    (p : Ω → ℝ) (e : Ω ≃ Ω) (hp : ∀ ω, p (e ω) = p ω)
    (action : ∀ ω, H (e ω) = swapFamily i j (H ω)) (r : ℤ) :
    mass p (fun ω => cladeScore ((H ω).image (expand blocks)) A C a b) r =
      mass p (fun ω => cladeScore ((H ω).image (expand blocks)) A C a b) (-r) := by
  sorry

/-- Theorem 3: zero mean. -/
theorem first_moment_zero (p : Ω → ℝ) (z : Ω → ℤ) (e : Ω ≃ Ω)
    (hp : ∀ ω, p (e ω) = p ω) (hz : ∀ ω, z (e ω) = -z ω) :
    firstMoment p z = 0 := by
  sorry

/-- Theorem 3: finite mixtures. -/
theorem mixture_mass_symmetric {Γ Ω : Type*} [Fintype Γ] [Fintype Ω]
    (w : Γ → ℝ) (p : Γ → Ω → ℝ) (z : Γ → Ω → ℤ)
    (symmetric : ∀ g r, mass (p g) (z g) r = mass (p g) (z g) (-r)) (r : ℤ) :
    (∑ g, w g * mass (p g) (z g) r) = ∑ g, w g * mass (p g) (z g) (-r) := by
  sorry

/-- Theorem 3: observation-kernel condition. -/
theorem observation_kernel_invariant {Ω Ψ : Type*} [Fintype Ω]
    (p : Ω → ℝ) (K : Ω → Ψ → ℝ) (e : Ω ≃ Ω) (f : Ψ ≃ Ψ)
    (hp : ∀ ω, p (e ω) = p ω)
    (hk : ∀ ω ψ, K (e ω) (f ψ) = K ω ψ) (ψ : Ψ) :
    (∑ ω, p ω * K ω (f ψ)) = ∑ ω, p ω * K ω ψ := by
  sorry

/-- Theorem 4: conditional product signs. -/
theorem product_sign_mass {ι : Type*} [Fintype ι] (p : ι → ℤ → ℝ)
    (symmetric : ∀ i r, p i (-r) = p i r) (a : ι → ℤ) (s : ι → Bool) :
    signMass p a s = ∏ i, p i (a i) := by
  sorry

/-- Theorem 4: exact inclusive-tail bound. -/
theorem rank_calibration {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (t : Ω → ℕ) (k : ℕ) : (rejected t k).card ≤ k := by
  sorry

/-- Theorem 4: signed-sum test. -/
theorem sign_rank_calibration (xs : List ℤ) (k : ℕ) :
    (rejected (fun i : Fin (signedSums xs).length =>
      ((signedSums xs).get i).natAbs) k).card ≤ k := by
  sorry

/-- Theorem 5: integer recurrence correctness. -/
theorem ways_correct (xs : List ℤ) (s : ℤ) :
    ways xs s = occurrences s (signedSums xs) := by
  sorry

/-- Theorem 5: sign-vector count. -/
theorem signed_sums_length (xs : List ℤ) : (signedSums xs).length = 2 ^ xs.length := by
  sorry

/-- Theorem 5: conditional first moment. -/
theorem signed_sums_mean_zero (xs : List ℤ) : (signedSums xs).sum = 0 := by
  sorry

/-- Theorem 5: conditional second moment. -/
theorem signed_sums_second_moment (xs : List ℤ) :
    squareSum (signedSums xs) = (2 : ℤ) ^ xs.length * squareSum xs := by
  sorry

/-- Theorem 5: uniform conditional variance. -/
theorem conditional_variance (xs : List ℤ) :
    (squareSum (signedSums xs) : ℚ) / (signedSums xs).length = (squareSum xs : ℚ) := by
  sorry

/-- Theorem 5: variance of the empirical invariant. -/
theorem conditional_mean_variance (xs : List ℤ) :
    ((squareSum (signedSums xs) : ℚ) / (signedSums xs).length) / (xs.length : ℚ) ^ 2 =
      (squareSum xs : ℚ) / (xs.length : ℚ) ^ 2 := by
  sorry

/-- Theorem 5: support bound. -/
theorem signed_sum_bound (xs : List ℤ) (s : ℤ) (hs : s ∈ signedSums xs) :
    |s| ≤ absoluteBudget xs := by
  sorry

/-- Theorem 5: finite DP support. -/
theorem ways_zero_outside_budget (xs : List ℤ) (s : ℤ) (h : absoluteBudget xs < |s|) :
    ways xs s = 0 := by
  sorry

/-- Proposition 6: actual binary quartet trees. -/
theorem examples_are_trees :
    (∀ i s, IsCaterpillar4 (leftSample i s)) ∧
      (∀ i s, IsCaterpillar4 (rightSample i s)) := by
  sorry

/-- Proposition 6: every clade marginal agrees. -/
theorem identical_clade_marginals :
    ∀ D : Finset (Fin 4), cladeCount leftSample D = cladeCount rightSample D := by
  sorry

/-- Proposition 6: both means vanish. -/
theorem example_zero_means :
    (∑ i, ∑ s : Bool, exampleScore (leftSample i s)) = 0 ∧
      (∑ i, ∑ s : Bool, exampleScore (rightSample i s)) = 0 := by
  sorry

/-- Proposition 6: different second moments. -/
theorem example_different_second_moments :
    (∑ i, ∑ s : Bool, exampleScore (leftSample i s) ^ 2) = 8 ∧
      (∑ i, ∑ s : Bool, exampleScore (rightSample i s) ^ 2) = 4 := by
  sorry

/-- Proposition 6: exact variances. -/
theorem example_variances : (8 : ℚ) / 6 = 4 / 3 ∧ (4 : ℚ) / 6 = 2 / 3 := by
  sorry

end CladeUncertaintyChallenge
