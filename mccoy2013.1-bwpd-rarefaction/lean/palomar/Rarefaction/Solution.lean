import Rarefaction.Depth
import Rarefaction.BalanceOne
import Rarefaction.Covariance
import Rarefaction.Tail

namespace RarefactionChallenge
open Finset Rarefaction

theorem split_fiber_card {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m k : ℕ) (hk : k ≤ m) :
    ((U.powersetCard m).filter (fun S => (S ∩ A).card = k)).card =
      A.card.choose k * (U.card - A.card).choose (m-k) := by
  exact Rarefaction.split_fiber_card U A hAU m k hk

theorem sampleMean_diversity {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (length : ε → ℝ) (f : ε → ℕ → ℝ) :
    sampleMean U m (diversity edges A length f) =
      ∑ e ∈ edges, length e * hypergeomMean U.card (A e).card m (f e) := by
  exact Rarefaction.sampleMean_diversity U m edges A hA length f

theorem expected_bwpd {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (length : ε → ℝ) (θ : ℝ) :
    sampleMean U m (bwpd edges A length θ m) =
      ∑ e ∈ edges, length e * hypergeomMean U.card (A e).card m (balanceWeight θ m) := by
  exact Rarefaction.expected_bwpd U m edges A hA length θ

theorem exponent_robustness_counterexample :
    balanceWeight 0 4 2 - hypergeomMean 4 2 3 (balanceWeight 0 3) = 0 ∧
    balanceWeight 1 4 2 - hypergeomMean 4 2 3 (balanceWeight 1 3) = 1/3 := by
  exact Rarefaction.exponent_robustness_counterexample

theorem sampleMean_average {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ) :
    sampleMean U m (fun S => (∑ i ∈ S, v i) / m) = (∑ i ∈ U, v i) / U.card := by
  exact Rarefaction.sampleMean_average U m hm hmN v

theorem sampleMean_concave_le {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ)
    (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1) (g : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Set.Icc 0 1) g) :
    sampleMean U m (fun S => g ((∑ i ∈ S, v i) / m)) ≤
      g ((∑ i ∈ U, v i) / U.card) := by
  exact Rarefaction.sampleMean_concave_le U m hm hmN v hv g hg

theorem concave_balance_profile (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => (2 * min x (1-x)) ^ θ) := by
  exact Rarefaction.concave_balance_profile θ hθ0 hθ1

theorem expected_balance_profile_le {α : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) (v : α → ℝ)
    (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    sampleMean U m (fun S => (2 * min ((∑ i ∈ S, v i) / m)
      (1-(∑ i ∈ S, v i) / m)) ^ θ) ≤
    (2 * min ((∑ i ∈ U, v i) / U.card) (1-(∑ i ∈ U, v i) / U.card)) ^ θ := by
  exact Rarefaction.expected_balance_profile_le U m hm hmN v hv θ hθ0 hθ1

theorem sampleMean_nested {α : Type*} [DecidableEq α] (U : Finset α)
    (m l : ℕ) (hml : m ≤ l) (hlN : l ≤ U.card) (F : Finset α → ℝ) :
    sampleMean U l (fun T => sampleMean T m F) = sampleMean U m F := by
  exact Rarefaction.sampleMean_nested U m l hml hlN F

theorem concave_depth_monotone {α : Type*} [DecidableEq α]
    (U : Finset α) (m l : ℕ) (hm : 0 < m) (hml : m ≤ l) (hlN : l ≤ U.card)
    (v : α → ℝ) (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1)
    (g : ℝ → ℝ) (hg : ConcaveOn ℝ (Set.Icc 0 1) g) :
    sampleMean U m (fun S => g ((∑ i ∈ S, v i) / m)) ≤
      sampleMean U l (fun T => g ((∑ i ∈ T, v i) / l)) := by
  exact Rarefaction.concave_depth_monotone U m l hm hml hlN v hv g hg

theorem balance_one_unbiased_iff {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (hsmall : 2*A.card ≤ U.card)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) :
    sampleMean U m (fun S => balanceWeight 1 m (S ∩ A).card) =
      balanceWeight 1 U.card A.card ↔ 2*A.card ≤ m := by
  exact Rarefaction.balance_one_unbiased_iff U A hAU hsmall m hm hmN

theorem expected_bwpd_one_unbiased_iff {α ε : Type*} [DecidableEq α]
    (U : Finset α) (edges : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hAU : ∀ e ∈ edges, A e ⊆ U) (hsmall : ∀ e ∈ edges, 2*(A e).card ≤ U.card)
    (hl : ∀ e ∈ edges, 0 ≤ length e) (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) :
    sampleMean U m (bwpd edges A length 1 m) = bwpd edges A length 1 U.card U ↔
      ∀ e ∈ edges, length e = 0 ∨ 2*(A e).card ≤ m := by
  exact Rarefaction.expected_bwpd_one_unbiased_iff U edges A length hAU hsmall hl m hm hmN

theorem three_fiber_card {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (m i j : ℕ) (hij : i + j ≤ m) :
    ((((A ∪ B) ∪ C).powersetCard m).filter
      fun S => (S ∩ A).card = i ∧ (S ∩ B).card = j).card =
        Nat.choose A.card i * Nat.choose B.card j * Nat.choose C.card (m - i - j) := by
  exact Rarefaction.three_fiber_card A B C hAB hAC hBC m i j hij

theorem sampleMean_three {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (h : ℕ → ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m (fun S => h (S ∩ A).card (S ∩ B).card) =
      threeMean A.card B.card C.card m h := by
  exact Rarefaction.sampleMean_three A B C hAB hAC hBC m h

theorem joint_disjoint {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      threeMean A.card B.card C.card m (fun i j => f i * g j) := by
  exact Rarefaction.joint_disjoint A B C hAB hAC hBC m f g

theorem joint_nested {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m
      (fun S => f (S ∩ A).card * g (S ∩ (A ∪ B)).card) =
      threeMean A.card B.card C.card m (fun i j => f i * g (i + j)) := by
  exact Rarefaction.joint_nested A B C hAB hAC hBC m f g

theorem sampleMean_joint_laminar {α : Type*} [DecidableEq α] (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U)
    (hcomp : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) = jointTable U m A B f g := by
  exact Rarefaction.sampleMean_joint_laminar U A B hA hB hcomp m f g

theorem variance_sum {α ι : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) (E : Finset ι)
    (length : ι → ℝ) (F : ι → Finset α → ℝ) :
    variance U m (fun S => ∑ e ∈ E, length e * F e S) =
      ∑ e ∈ E, ∑ f ∈ E, length e * length f * covariance U m (F e) (F f) := by
  exact Rarefaction.variance_sum U m E length F

theorem variance_diversity {α ι : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) (E : Finset ι) (length : ι → ℝ)
    (side : ι → Finset α) (score : ι → ℕ → ℝ)
    (hside : ∀ e ∈ E, side e ⊆ U) (hlam : Laminar E side) :
    variance U m (diversity E side length score) =
      ∑ e ∈ E, ∑ f ∈ E, length e * length f *
        (jointTable U m (side e) (side f) (score e) (score f) -
          hypergeomMean U.card (side e).card m (score e) *
            hypergeomMean U.card (side f).card m (score f)) := by
  exact Rarefaction.variance_diversity U m E length side score hside hlam

theorem balanceWeight_eq_balancePower (θ : ℝ) (m k : ℕ) (hk : k ≤ m) :
    balanceWeight θ m k = balancePower θ m (min k (m - k)) := by
  exact Rarefaction.balanceWeight_eq_balancePower θ m k hk

theorem balance_tail_transform (m : ℕ) (w h : ℕ → ℝ) (hzero : h 0 = 0) :
    (∑ k ∈ range (m + 1), w k * h (min k (m - k))) =
      ∑ r ∈ range (m + 1), (h (r + 1) - h r) *
        (∑ k ∈ range (m + 1), if r < min k (m - k) then w k else 0) := by
  exact Rarefaction.balance_tail_transform m w h hzero

theorem triangle_card_le (m : ℕ) : (triangle m).card ≤ (m + 1) ^ 2 := by
  exact Rarefaction.triangle_card_le m

end RarefactionChallenge
