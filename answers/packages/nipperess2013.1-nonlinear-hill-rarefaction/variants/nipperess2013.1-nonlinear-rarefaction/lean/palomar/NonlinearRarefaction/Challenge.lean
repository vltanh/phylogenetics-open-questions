import Mathlib

/-! Definitions shared literally with the independent Palomar Challenge. -/

noncomputable section
open scoped BigOperators

namespace NonlinearRarefaction

/-- A binary representation of an arbitrary rooted finite tree. Root and refinement
nodes may carry zero-length incoming edges. A tip stores its number of distinct observations. -/
inductive Tree (α : Type) where
  | tip : α → ℕ → Tree α
  | fork : α → Tree α → Tree α → Tree α

/-- Individual observations are distinguishable, including replicates at the same tip. -/
def Obs {α : Type} : Tree α → Type
  | .tip _ n => Fin n
  | .fork _ l r => Obs l ⊕ Obs r

instance obsFintype {α : Type} : (t : Tree α) → Fintype (Obs t)
  | .tip _ n => inferInstanceAs (Fintype (Fin n))
  | .fork _ l r =>
      letI : Fintype (Obs l) := obsFintype l
      letI : Fintype (Obs r) := obsFintype r
      inferInstanceAs (Fintype (Obs l ⊕ Obs r))

def population {α : Type} : Tree α → ℕ
  | .tip _ n => n
  | .fork _ l r => population l + population r

/-- Uniform rarefaction consists of the actual subsets of individuals of the required size. -/
def samples {α : Type} (t : Tree α) (m : ℕ) : Finset (Finset (Obs t)) :=
  (Finset.univ : Finset (Obs t)).powersetCard m

/-- Product of arbitrary local responses to the selected descendant count. -/
def weight {α : Type} (f : α → ℕ → ℝ) : (t : Tree α) → Finset (Obs t) → ℝ
  | .tip a _, S => f a S.card
  | .fork a l r, S => f a S.card * weight f l S.toLeft * weight f r S.toRight

/-- Additive local score; entropy and lineage length are special cases. -/
def score {α : Type} (g : α → ℕ → ℝ) : (t : Tree α) → Finset (Obs t) → ℝ
  | .tip a _, S => g a S.card
  | .fork a l r, S => g a S.card + score g l S.toLeft + score g r S.toRight

/-- The count-convolution recurrence, evaluated as arrays through the requested count. -/
def dp {α : Type} (f : α → ℕ → ℝ) : Tree α → ℕ → ℝ
  | .tip a n, k => (n.choose k : ℝ) * f a k
  | .fork a l r, k => f a k * ∑ i ∈ Finset.range (k + 1), dp f l i * dp f r (k - i)

/-- Unnormalized finite-population weighted count. -/
def subsetSum {α : Type} (f : α → ℕ → ℝ) (t : Tree α) (m : ℕ) : ℝ :=
  ∑ S : Finset (Obs t), if S.card = m then weight f t S else 0

def average {β : Type*} (U : Finset β) (X : β → ℝ) : ℝ :=
  (∑ x ∈ U, X x) / U.card

def variance {β : Type*} (U : Finset β) (X : β → ℝ) : ℝ :=
  average U (fun x => (X x - average U X) ^ 2)

/-- Equal length from the top of the incoming edge to each tip; zero-length
binary refinements allow multifurcations. -/
def Clock {α : Type} (ell : α → ℝ) : Tree α → ℝ → Prop
  | .tip a _, T => ell a = T
  | .fork a l r, T => Clock ell l (T - ell a) ∧ Clock ell r (T - ell a)

/-- This is (-ell * p * log p)/T, with p=k/m and 0 log 0=0.
Lean's total logarithm has log 0=0, so the endpoint convention is literal. -/
def entropyTerm {α : Type} (ell : α → ℝ) (T : ℝ) (m : ℕ) (a : α) (k : ℕ) : ℝ :=
  -(ell a) * ((k : ℝ) / m) * Real.log ((k : ℝ) / m) / T

/-- Realized order-one total phylogenetic diversity at a fixed positive normalizer. -/
def pdOne {α : Type} (ell : α → ℝ) (T : ℝ) (m : ℕ) (t : Tree α)
    (S : Finset (Obs t)) : ℝ :=
  T * Real.exp (score (entropyTerm ell T m) t S)

/-- All real moments, including the first two and negative moments. -/
def moment {α : Type} (ell : α → ℝ) (T : ℝ) (m : ℕ) (t : Tree α) (s : ℝ) : ℝ :=
  average (samples t m) (fun S => pdOne ell T m t S ^ s)

def momentDP {α : Type} (ell : α → ℝ) (T : ℝ) (m : ℕ) (t : Tree α) (s : ℝ) : ℝ :=
  T ^ s * dp (fun a k => Real.exp (s * entropyTerm ell T m a k)) t m /
    (population t).choose m

/-- The nonlinear transform of the expected branch-frequency profile. -/
def transformedProfile {α : Type} (ell : α → ℝ) (T : ℝ) (m : ℕ) (t : Tree α) : ℝ :=
  T * Real.exp (average (samples t m) (score (entropyTerm ell T m) t))

def nodeCount {α : Type} : Tree α → ℕ
  | .tip _ _ => 1
  | .fork _ l r => 1 + nodeCount l + nodeCount r

/-- A conservative count of scalar arithmetic operations for filling arrays
0,...,m. Input preprocessing and evaluation of local real functions are additional. -/
def operationBudget {α : Type} (m : ℕ) : Tree α → ℕ
  | .tip _ _ => 4 * (m + 1)
  | .fork _ l r => 4 * (m + 1) ^ 2 + operationBudget m l + operationBudget m r

end NonlinearRarefaction

noncomputable section
open scoped BigOperators
open NonlinearRarefaction
namespace NonlinearRarefactionChallenge
variable {α : Type}

/- Lemma 1. Intentional statement-only placeholder. -/
theorem card_obs (t : NonlinearRarefaction.Tree α) : Fintype.card (Obs t) = population t := by
  sorry

/- Lemma 1. Intentional statement-only placeholder. -/
theorem card_samples (t : NonlinearRarefaction.Tree α) (m : ℕ) : (samples t m).card = (population t).choose m := by
  sorry

/- Lemma 1. Intentional statement-only placeholder. -/
theorem samples_nonempty (t : NonlinearRarefaction.Tree α) {m : ℕ} (hm : m ≤ population t) :
    (samples t m).Nonempty := by
  sorry

/- Lemma 2. Intentional statement-only placeholder. -/
theorem subset_split {β γ : Type*} (S : Finset (β ⊕ γ)) :
    S.toLeft.disjSum S.toRight = S ∧ S.toLeft.card + S.toRight.card = S.card := by
  sorry

/- Lemma 2. Intentional statement-only placeholder. -/
theorem subsetSum_tip (f : α → ℕ → ℝ) (a : α) (n m : ℕ) :
    subsetSum f (.tip a n) m = (n.choose m : ℝ) * f a m := by
  sorry

/- Lemma 2. Intentional statement-only placeholder. -/
theorem subsetSum_fork (f : α → ℕ → ℝ) (a : α) (l r : NonlinearRarefaction.Tree α) (m : ℕ) :
    subsetSum f (.fork a l r) m =
      f a m * ∑ i ∈ Finset.range (m + 1), subsetSum f l i * subsetSum f r (m - i) := by
  sorry

/- Theorem 3. Intentional statement-only placeholder. -/
theorem dp_correct (f : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    dp f t m = ∑ S ∈ samples t m, weight f t S := by
  sorry

/- Theorem 3. Intentional statement-only placeholder. -/
theorem average_product (f : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    average (samples t m) (weight f t) = dp f t m / (population t).choose m := by
  sorry

/- Lemma 4. Intentional statement-only placeholder. -/
theorem clock_lineage (ell : α → ℝ) (t : NonlinearRarefaction.Tree α) (T : ℝ) (h : Clock ell t T)
    (S : Finset (Obs t)) :
    score (fun a k => ell a * (k : ℝ)) t S = T * (S.card : ℝ) := by
  sorry

/- Theorem 5. Intentional statement-only placeholder. -/
theorem weight_exp_score (g : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (s : ℝ)
    (S : Finset (Obs t)) :
    weight (fun a k => Real.exp (s * g a k)) t S = Real.exp (s * score g t S) := by
  sorry

/- Theorem 5. Intentional statement-only placeholder. -/
theorem exact_moment (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (s : ℝ) :
    moment ell T m t s = momentDP ell T m t s := by
  sorry

/- Lemma 6. Intentional statement-only placeholder. -/
theorem variance_eq {β : Type*} (U : Finset β) (hU : U.Nonempty) (X : β → ℝ) :
    variance U X = average U (fun x => X x ^ 2) - (average U X) ^ 2 := by
  sorry

/- Lemma 6. Intentional statement-only placeholder. -/
theorem exact_variance (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    variance (samples t m) (pdOne ell T m t) =
      momentDP ell T m t 2 - (momentDP ell T m t 1) ^ 2 := by
  sorry

/- Theorem 7. Intentional statement-only placeholder. -/
theorem profile_le_mean (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    transformedProfile ell T m t ≤ average (samples t m) (pdOne ell T m t) := by
  sorry

/- Theorem 7. Intentional statement-only placeholder. -/
theorem profile_eq_mean_iff (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    transformedProfile ell T m t = average (samples t m) (pdOne ell T m t) ↔
      ∀ ⦃S⦄, S ∈ samples t m → ∀ ⦃R⦄, R ∈ samples t m →
        score (entropyTerm ell T m) t S = score (entropyTerm ell T m) t R := by
  sorry

/- Theorem 7. Intentional statement-only placeholder. -/
theorem profile_lt_mean (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t)
    (S R : Finset (Obs t)) (hS : S ∈ samples t m) (hR : R ∈ samples t m)
    (hne : score (entropyTerm ell T m) t S ≠ score (entropyTerm ell T m) t R) :
    transformedProfile ell T m t < average (samples t m) (pdOne ell T m t) := by
  sorry

/- Proposition 8. Intentional statement-only placeholder. -/
theorem operation_bound (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    operationBudget m t ≤ 4 * nodeCount t * (m + 1) ^ 2 := by
  sorry

end NonlinearRarefactionChallenge
