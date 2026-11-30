import Mathlib
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Rarefaction

open Finset

/-- Uniform mean over the actual fixed-size subsets of the observed individuals. -/
noncomputable def sampleMean {α : Type*} (U : Finset α) (m : ℕ)
    (F : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard m, F S) / (U.card.choose m : ℝ)

/-- Edge-additive score; `A e` lists the individual reads on one side of edge `e`. -/
noncomputable def diversity {α ε : Type*} [DecidableEq α]
    (edges : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (f : ε → ℕ → ℝ) (S : Finset α) : ℝ :=
  ∑ e ∈ edges, length e * f e (S ∩ A e).card

/-- The endpoint convention makes theta zero unrooted phylogenetic diversity. -/
noncomputable def balanceWeight (θ : ℝ) (m k : ℕ) : ℝ :=
  if k = 0 ∨ m ≤ k then 0 else (2 * (min k (m-k) : ℝ) / m) ^ θ

noncomputable def bwpd {α ε : Type*} [DecidableEq α]
    (edges : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (θ : ℝ) (m : ℕ) (S : Finset α) : ℝ :=
  diversity edges A length (fun _ k => balanceWeight θ m k) S

/-- An explicitly evaluable hypergeometric transform. -/
noncomputable def hypergeomMean (N a m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range (m+1), ((a.choose k * (N-a).choose (m-k) : ℕ) : ℝ) * f k) /
    (N.choose m : ℝ)

end Rarefaction

namespace Rarefaction
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

noncomputable def balancePower (θ : ℝ) (m r : ℕ) : ℝ :=
  if r = 0 then 0 else Real.rpow (2 * (r : ℝ) / m) θ

/-- Feasible first two counts for a three-cell partition of an m-subset. -/
def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (m + 1)) ×ˢ (range (m + 1))).filter fun p => p.1 + p.2 ≤ m

/-- Exact three-cell transform. The third count is forced by the sample size. -/
noncomputable def threeMean (a b c m : ℕ) (h : ℕ → ℕ → ℝ) : ℝ :=
  (∑ p ∈ triangle m,
      ((Nat.choose a p.1 * Nat.choose b p.2 *
        Nat.choose c (m - p.1 - p.2) : ℕ) : ℝ) * h p.1 p.2) /
    (Nat.choose (a + b + c) m : ℝ)

/-- A rooted-tree input is supplied through its laminar family of descendant sets. -/
def Laminar (E : Finset ι) (side : ι → Finset α) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, side e ⊆ side f ∨ side f ⊆ side e ∨ Disjoint (side e) (side f)

/-- Joint-moment algorithm for nested/disjoint sides, using three-cell tables. -/
noncomputable def jointTable (U : Finset α) (m : ℕ) (A B : Finset α)
    (f g : ℕ → ℝ) : ℝ :=
  if A ⊆ B then
    threeMean A.card (B \ A).card (U \ B).card m (fun i j => f i * g (i + j))
  else if B ⊆ A then
    threeMean B.card (A \ B).card (U \ A).card m (fun i j => g i * f (i + j))
  else
    threeMean A.card B.card (U \ (A ∪ B)).card m (fun i j => f i * g j)

noncomputable def covariance (U : Finset α) (m : ℕ)
    (F G : Finset α → ℝ) : ℝ :=
  sampleMean U m (fun S => F S * G S) - sampleMean U m F * sampleMean U m G

noncomputable def variance (U : Finset α) (m : ℕ) (F : Finset α → ℝ) : ℝ :=
  covariance U m F F

end Rarefaction

namespace RarefactionChallenge
open Finset Rarefaction

theorem split_fiber_card {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m k : ℕ) (hk : k ≤ m) :
    ((U.powersetCard m).filter (fun S => (S ∩ A).card = k)).card =
      A.card.choose k * (U.card - A.card).choose (m-k) := by
  sorry

theorem sampleMean_diversity {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (length : ε → ℝ) (f : ε → ℕ → ℝ) :
    sampleMean U m (diversity edges A length f) =
      ∑ e ∈ edges, length e * hypergeomMean U.card (A e).card m (f e) := by
  sorry

theorem expected_bwpd {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (length : ε → ℝ) (θ : ℝ) :
    sampleMean U m (bwpd edges A length θ m) =
      ∑ e ∈ edges, length e * hypergeomMean U.card (A e).card m (balanceWeight θ m) := by
  sorry

theorem exponent_robustness_counterexample :
    balanceWeight 0 4 2 - hypergeomMean 4 2 3 (balanceWeight 0 3) = 0 ∧
    balanceWeight 1 4 2 - hypergeomMean 4 2 3 (balanceWeight 1 3) = 1/3 := by
  sorry

theorem sampleMean_average {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ) :
    sampleMean U m (fun S => (∑ i ∈ S, v i) / m) = (∑ i ∈ U, v i) / U.card := by
  sorry

theorem sampleMean_concave_le {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ)
    (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1) (g : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Set.Icc 0 1) g) :
    sampleMean U m (fun S => g ((∑ i ∈ S, v i) / m)) ≤
      g ((∑ i ∈ U, v i) / U.card) := by
  sorry

theorem concave_balance_profile (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => (2 * min x (1-x)) ^ θ) := by
  sorry

theorem expected_balance_profile_le {α : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ)
    (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    sampleMean U m (fun S => (2 * min ((∑ i ∈ S, v i) / m)
      (1-(∑ i ∈ S, v i) / m)) ^ θ) ≤
    (2 * min ((∑ i ∈ U, v i) / U.card) (1-(∑ i ∈ U, v i) / U.card)) ^ θ := by
  sorry

theorem sampleMean_nested {α : Type*} [DecidableEq α] (U : Finset α)
    (m l : ℕ) (hml : m ≤ l) (hlN : l ≤ U.card) (F : Finset α → ℝ) :
    sampleMean U l (fun T => sampleMean T m F) = sampleMean U m F := by
  sorry

theorem concave_depth_monotone {α : Type*} [DecidableEq α]
    (U : Finset α) (m l : ℕ) (hm : 0 < m) (hml : m ≤ l) (hlN : l ≤ U.card)
    (v : α → ℝ) (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1)
    (g : ℝ → ℝ) (hg : ConcaveOn ℝ (Set.Icc 0 1) g) :
    sampleMean U m (fun S => g ((∑ i ∈ S, v i) / m)) ≤
      sampleMean U l (fun T => g ((∑ i ∈ T, v i) / l)) := by
  sorry

theorem balance_one_unbiased_iff {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (hsmall : 2*A.card ≤ U.card)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) :
    sampleMean U m (fun S => balanceWeight 1 m (S ∩ A).card) =
      balanceWeight 1 U.card A.card ↔ 2*A.card ≤ m := by
  sorry

theorem expected_bwpd_one_unbiased_iff {α ε : Type*} [DecidableEq α]
    (U : Finset α) (edges : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hAU : ∀ e ∈ edges, A e ⊆ U) (hsmall : ∀ e ∈ edges, 2*(A e).card ≤ U.card)
    (hl : ∀ e ∈ edges, 0 ≤ length e) (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) :
    sampleMean U m (bwpd edges A length 1 m) = bwpd edges A length 1 U.card U ↔
      ∀ e ∈ edges, length e = 0 ∨ 2*(A e).card ≤ m := by
  sorry

theorem three_fiber_card {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (m i j : ℕ) (hij : i + j ≤ m) :
    ((((A ∪ B) ∪ C).powersetCard m).filter
      fun S => (S ∩ A).card = i ∧ (S ∩ B).card = j).card =
        Nat.choose A.card i * Nat.choose B.card j * Nat.choose C.card (m - i - j) := by
  sorry

theorem sampleMean_three {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (h : ℕ → ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m (fun S => h (S ∩ A).card (S ∩ B).card) =
      threeMean A.card B.card C.card m h := by
  sorry

theorem joint_disjoint {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      threeMean A.card B.card C.card m (fun i j => f i * g j) := by
  sorry

theorem joint_nested {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m
      (fun S => f (S ∩ A).card * g (S ∩ (A ∪ B)).card) =
      threeMean A.card B.card C.card m (fun i j => f i * g (i + j)) := by
  sorry

theorem sampleMean_joint_laminar {α : Type*} [DecidableEq α] (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U)
    (hcomp : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) = jointTable U m A B f g := by
  sorry

theorem variance_sum {α ι : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) (E : Finset ι)
    (length : ι → ℝ) (F : ι → Finset α → ℝ) :
    variance U m (fun S => ∑ e ∈ E, length e * F e S) =
      ∑ e ∈ E, ∑ f ∈ E, length e * length f * covariance U m (F e) (F f) := by
  sorry

theorem variance_diversity {α ι : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) (E : Finset ι) (length : ι → ℝ)
    (side : ι → Finset α) (score : ι → ℕ → ℝ)
    (hside : ∀ e ∈ E, side e ⊆ U) (hlam : Laminar E side) :
    variance U m (diversity E side length score) =
      ∑ e ∈ E, ∑ f ∈ E, length e * length f *
        (jointTable U m (side e) (side f) (score e) (score f) -
          hypergeomMean U.card (side e).card m (score e) *
            hypergeomMean U.card (side f).card m (score f)) := by
  sorry

theorem balanceWeight_eq_balancePower (θ : ℝ) (m k : ℕ) (hk : k ≤ m) :
    balanceWeight θ m k = balancePower θ m (min k (m - k)) := by
  sorry

theorem balance_tail_transform (m : ℕ) (w h : ℕ → ℝ) (hzero : h 0 = 0) :
    (∑ k ∈ range (m + 1), w k * h (min k (m - k))) =
      ∑ r ∈ range (m + 1), (h (r + 1) - h r) *
        (∑ k ∈ range (m + 1), if r < min k (m - k) then w k else 0) := by
  sorry

theorem triangle_card_le (m : ℕ) : (triangle m).card ≤ (m + 1) ^ 2 := by
  sorry

end RarefactionChallenge
