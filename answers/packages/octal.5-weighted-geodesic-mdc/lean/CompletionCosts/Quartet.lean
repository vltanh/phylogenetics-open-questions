module
public import CompletionCosts.Model

@[expose] public noncomputable section

namespace CompletionCosts

open Finset

theorem quartetJoint {α β γ : Type*} (M : Finset α) (edges : Finset β)
    (family : Finset γ) (p : γ → α → β) (c : α → β → ℕ)
    (nonempty : edges.Nonempty)
    (realize : ∀ a : α → β, (∀ x ∈ M, a x ∈ edges) →
      ∃ G ∈ family, ∀ x ∈ M, p G x = a x) :
    ∃ g ∈ family, ∀ x ∈ M, p g x ∈ edges ∧ ∀ e ∈ edges, c x (p g x) ≤ c x e := by
  choose a mem minimize using fun x => exists_min_image edges (c x) nonempty
  obtain ⟨g, hg, placed⟩ := realize a (fun x _ => mem x)
  refine ⟨g, hg, ?_⟩
  intro x hx
  rw [placed x hx]
  exact ⟨mem x, minimize x⟩

theorem quartetCertificate {α β γ : Type*} (M : Finset α) (edges : Finset β)
    (family : Finset γ) (p : γ → α → β) (c : α → β → ℕ)
    (loss residual : γ → ℕ) (fixed B : ℕ) (g : γ) (feasible : g ∈ family)
    (legal : ∀ G ∈ family, ∀ x ∈ M, p G x ∈ edges)
    (minimum : ∀ x ∈ M, ∀ e ∈ edges, c x (p g x) ≤ c x e)
    (decomposition : ∀ G ∈ family,
      loss G = fixed + (∑ x ∈ M, c x (p G x)) + residual G)
    (cap : ∀ G ∈ family, residual G ≤ B) :
    let L := fixed + ∑ x ∈ M, c x (p g x)
    let excess := fun (G : γ) (x : α) => c x (p G x) - c x (p g x)
    (∀ G ∈ family, L ≤ loss G ∧
      loss G = L + (∑ x ∈ M, excess G x) + residual G) ∧
    loss g ≤ L + B ∧
    (∀ G ∈ family, loss g ≤ loss G + B) ∧
    ∀ incumbent ∈ family, ∀ G ∈ family, loss G ≤ loss incumbent →
      (∑ x ∈ M, excess G x) ≤ loss incumbent - L ∧
      ∀ x ∈ M, excess G x ≤ loss incumbent - L := by
  intro L excess
  have exactLoss (G : γ) (hg : G ∈ family) :
      loss G = L + (∑ x ∈ M, excess G x) + residual G := by
    have costs : (∑ x ∈ M, c x (p g x)) + (∑ x ∈ M, excess G x) =
        ∑ x ∈ M, c x (p G x) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => Nat.add_sub_of_le (minimum x hx _ (legal G hg x hx))
    unfold L
    rw [decomposition G hg, ← costs, ← add_assoc fixed]
  have lower (G : γ) (hg : G ∈ family) : L ≤ loss G := by
    rw [exactLoss G hg]
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have upper : loss g ≤ L + B := by
    rw [decomposition g feasible]
    exact Nat.add_le_add_left (cap g feasible) _
  refine ⟨fun G hg => ⟨lower G hg, exactLoss G hg⟩, upper,
    fun G hg => upper.trans (Nat.add_le_add_right (lower G hg) _), ?_⟩
  intro incumbent _ G hg beat
  have small : (∑ x ∈ M, excess G x) ≤ loss incumbent - L := by
    rw [exactLoss G hg] at beat
    omega
  exact ⟨small, fun x hx => (single_le_sum (f := excess G) (fun _ _ => Nat.zero_le _) hx).trans small⟩

theorem quartetMovement {α β γ : Type*} (M : Finset α) (family : Finset γ)
    (p : γ → α → β) (c : α → β → ℕ) (loss residual : γ → ℕ)
    (fixed b : ℕ) (d : β → β → ℕ) (g : γ)
    (decomposition : ∀ G ∈ family,
      loss G = fixed + (∑ x ∈ M, c x (p G x)) + residual G)
    (separate : ∀ G ∈ family, ∀ x ∈ M,
      b * d (p g x) (p G x) ≤ c x (p g x) + c x (p G x)) :
    ∀ incumbent ∈ family, ∀ G ∈ family, loss G ≤ loss incumbent →
      b * (∑ x ∈ M, d (p g x) (p G x)) ≤
      (∑ x ∈ M, c x (p g x)) + (loss incumbent - fixed) := by
  intro incumbent _ G hg beat
  have h := sum_le_sum (s := M) (separate G hg)
  rw [← mul_sum, sum_add_distrib] at h
  rw [decomposition G hg] at beat
  exact h.trans (Nat.add_le_add_left (by omega) _)

private lemma tripleIncidences {ι : Type*} (I : Finset ι) (w : ι → ℕ) :
    (∑ A ∈ I.powersetCard 3, ∑ i ∈ A, w i) = (∑ i ∈ I, w i) * (I.card - 1).choose 2 := by
  classical
  calc
    _ = ∑ A ∈ I.powersetCard 3, ∑ i ∈ I, if i ∈ A then w i else 0 := by
      refine sum_congr rfl fun A ha => ?_
      rw [← sum_filter, filter_mem_eq_of_subset (mem_powersetCard.mp ha).1]
    _ = _ := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have n : ((I.powersetCard 3).filter (fun A => i ∈ A)).card = (I.card - 1).choose 2 := by
        simpa using card_filter_powersetCard_subset {i} I 3
          (singleton_subset_iff.mpr hi) (by simp)
      rw [← sum_filter, sum_const, n, nsmul_eq_mul, Nat.cast_id, mul_comm]

private lemma sizeProduct {ι : Type*} (A : Finset ι) (size : ι → ℕ)
    (positive : ∀ i ∈ A, 0 < size i) :
    1 + (∑ i ∈ A, (size i - 1)) ≤ ∏ i ∈ A, size i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have a : 1 ≤ size i := positive i (mem_insert_self _ _)
    have b := ih fun j hj => positive j (mem_insert_of_mem hj)
    rw [sum_insert hi, prod_insert hi]
    apply le_trans _ (Nat.mul_le_mul_left (size i) b)
    have c := Nat.mul_le_mul_right (∑ j ∈ S, (size j - 1)) a
    rw [one_mul] at c
    rw [mul_add, mul_one]
    omega

private lemma chooseThreeMore (d : ℕ) :
    (d + 2).choose 3 = d^2 + d.choose 3 := by
  have two : 2 * d.choose 2 + d = d^2 := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
      nlinarith
  rw [Nat.choose_succ_succ (d+1) 2, Nat.choose_succ_succ d 1, Nat.choose_succ_succ d 2,
    Nat.choose_one_right]
  change d + d.choose 2 + (d.choose 2 + d.choose 3) = _
  omega

theorem quartetTriples {ι : Type*} (I : Finset ι) (size : ι → ℕ) (d r : ℕ)
    (blocks : I.card = d + 2) (total : (∑ i ∈ I, size i) = r)
    (positive : ∀ i ∈ I, 0 < size i) :
    d * (r - 2) + d.choose 3 + (r - d - 2) * d.choose 2 ≤
      ∑ A ∈ I.powersetCard 3, ∏ i ∈ A, size i := by
  let e := ∑ i ∈ I, (size i - 1)
  have count : I.card + e = r := by
    calc
      _ = (∑ _i ∈ I, 1) + (∑ i ∈ I, (size i - 1)) := by simp [e]
      _ = ∑ i ∈ I, size i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => Nat.add_sub_of_le (positive i hi)
      _ = r := total
  have h₁ : r - 2 = d + e := by omega
  have h₂ : r - d - 2 = e := by omega
  calc
    _ = (∑ A ∈ I.powersetCard 3, (1 + ∑ i ∈ A, (size i - 1))) := by
      rw [sum_add_distrib, tripleIncidences I (fun i => size i - 1), sum_const, card_powersetCard,
        nsmul_eq_mul, mul_one, blocks, chooseThreeMore, h₁, h₂]
      change _ = d ^ 2 + d.choose 3 + e * (d+1).choose 2
      rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
      ring
    _ ≤ _ := sum_le_sum fun A ha =>
      sizeProduct A size fun i hi => positive i ((mem_powersetCard.mp ha).1 hi)

end CompletionCosts
