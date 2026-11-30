import SoftwiredCounting.Counting
import SoftwiredCounting.Amplification

namespace SoftwiredCounting

open SoftwiredAmplification

variable {n m : ℕ} (H : EdgeData n m)

/-- Characteristic functions of independent vertex sets in the source graph. -/
def independentAssignments : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun a => ∀ e : Fin m,
    ¬(a (H.left e) = true ∧ a (H.right e) = true))

abbrev Spin (n : ℕ) := Bool × (Fin n → Bool)

def triangleScore (p : Spin n) : ℕ :=
  ∑ e : Fin m, triangleWeight p.1 (p.2 (H.left e)) (p.2 (H.right e))

def normalizeSpin (p : Spin n) : Spin n :=
  (p.1, fun i => decide (p.2 i = p.1))

theorem normalizeSpin_involutive : Function.Involutive (normalizeSpin (n := n)) := by
  rintro ⟨b, a⟩
  apply Prod.ext rfl
  funext i
  cases b <;> cases h : a i <;> simp [normalizeSpin, h]

theorem triangleScore_le (p : Spin n) : triangleScore H p ≤ 2 * m := by
  calc
    triangleScore H p ≤ ∑ _e : Fin m, 2 := by
      exact Finset.sum_le_sum (fun _ _ => triangleWeight_le_two _ _ _)
    _ = 2 * m := by simp [Nat.mul_comm]

theorem triangleScore_eq_top_iff (p : Spin n) :
    triangleScore H p = 2 * m ↔
      ∀ e : Fin m, ¬(p.2 (H.left e) = p.1 ∧ p.2 (H.right e) = p.1) := by
  have h := Finset.sum_eq_sum_iff_of_le
    (s := (Finset.univ : Finset (Fin m)))
    (f := fun e => triangleWeight p.1 (p.2 (H.left e)) (p.2 (H.right e)))
    (g := fun _ => 2) (fun _ _ => triangleWeight_le_two _ _ _)
  simpa [triangleScore, triangleWeight_eq_two_iff, Nat.mul_comm] using h

/-- The leading coefficient counts each independent set twice, for the two pivot colors. -/
theorem triangle_top_count :
    topCount Finset.univ (triangleScore H) (2 * m) =
      2 * (independentAssignments H).card := by
  classical
  let top : Finset (Spin n) := Finset.univ.filter (fun p => triangleScore H p = 2*m)
  let target : Finset (Spin n) := Finset.univ.product (independentAssignments H)
  have hmem : ∀ p, p ∈ top ↔ normalizeSpin p ∈ target := by
    intro p
    simp [top, target, independentAssignments, normalizeSpin, triangleScore_eq_top_iff]
  have hcard : top.card = target.card := by
    apply Finset.card_bij (fun p _ => normalizeSpin p)
    · intro p hp
      exact (hmem p).mp hp
    · intro p hp q hq heq
      exact normalizeSpin_involutive.injective heq
    · intro p hp
      refine ⟨normalizeSpin p, ?_, normalizeSpin_involutive p⟩
      apply (hmem _).mpr
      simpa only [normalizeSpin_involutive p] using hp
  simpa [top, target, topCount] using hcard

/-- Split the n+1 colors into a pivot and the n original vertices. -/
def colorEquiv (n : ℕ) : Spin n ≃ (Fin (n + 1) → Bool) where
  toFun p i := if h : i.val < n then p.2 ⟨i.val, h⟩ else p.1
  invFun c := (c (Fin.last n), fun i => c i.castSucc)
  left_inv := by
    rintro ⟨b, a⟩
    apply Prod.ext
    · simp
    · funext i
      simp [i.isLt]
  right_inv := by
    intro c
    funext i
    dsimp
    split_ifs with hi
    · congr 1
      apply Fin.ext
      rfl
    · congr 1
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_last]
      omega

def replicatedEdgeEquiv (m k : ℕ) : ((Fin m × Fin 3) × Fin k) ≃ Fin (m * 3 * k) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin k))).trans finProdFinEquiv

def triangleLeft (e : Fin m) (t : Fin 3) : Fin (n + 1) :=
  if t.val = 0 then Fin.last n
  else if t.val = 1 then (H.left e).castSucc else (H.right e).castSucc

def triangleRight (e : Fin m) (t : Fin 3) : Fin (n + 1) :=
  if t.val = 0 then (H.left e).castSucc
  else if t.val = 1 then (H.right e).castSucc else Fin.last n

theorem triangle_distinct (e : Fin m) (t : Fin 3) :
    triangleLeft H e t ≠ triangleRight H e t := by
  fin_cases t
  · intro h
    have hv := congrArg Fin.val h
    have := (H.left e).isLt
    simp [triangleLeft, triangleRight] at hv
    omega
  · simpa [triangleLeft, triangleRight] using H.distinct e
  · intro h
    have hv := congrArg Fin.val h
    have := (H.right e).isLt
    simp [triangleLeft, triangleRight] at hv
    omega

/-- One labelled triangle per source edge, with k parallel copies of each triangle edge. -/
def amplifiedData (k : ℕ) : EdgeData (n + 1) (m * 3 * k) where
  left e :=
    let p := (replicatedEdgeEquiv m k).symm e
    triangleLeft H p.1.1 p.1.2
  right e :=
    let p := (replicatedEdgeEquiv m k).symm e
    triangleRight H p.1.1 p.1.2
  distinct e := triangle_distinct H _ _

theorem cut_card_as_sum {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) :
    (cut G a).card = ∑ e : Fin m, cutBit (a (G.left e)) (a (G.right e)) := by
  classical
  rw [Finset.card_eq_sum_ones]
  unfold cut
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : a (G.left e) = a (G.right e) <;> simp [cutBit, h]

theorem triangle_edge_sum (c : Fin (n + 1) → Bool) (e : Fin m) :
    (∑ t : Fin 3, cutBit (c (triangleLeft H e t)) (c (triangleRight H e t))) =
      triangleWeight (c (Fin.last n)) (c (H.left e).castSucc) (c (H.right e).castSucc) := by
  simp [Fin.sum_univ_succ, triangleLeft, triangleRight, triangleWeight, Nat.add_assoc]

theorem amplified_cut_card (k : ℕ) (c : Fin (n + 1) → Bool) :
    (cut (amplifiedData H k) c).card =
      k * triangleScore H ((colorEquiv n).symm c) := by
  classical
  rw [cut_card_as_sum]
  rw [← (replicatedEdgeEquiv m k).sum_comp
    (fun e => cutBit (c ((amplifiedData H k).left e))
      (c ((amplifiedData H k).right e)))]
  simp only [amplifiedData, Equiv.symm_apply_apply, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← Finset.mul_sum, triangle_edge_sum]
  rfl

theorem amplified_partition (k : ℕ) :
    partitionFunction (amplifiedData H k) =
      weightedSum Finset.univ (fun p : Spin n => k * triangleScore H p) 2 := by
  classical
  unfold partitionFunction weightedSum
  rw [← (colorEquiv n).sum_comp
    (fun c => 2 ^ (cut (amplifiedData H k) c).card)]
  apply Finset.sum_congr rfl
  intro p _
  rw [amplified_cut_card, Equiv.symm_apply_apply]

theorem spin_card_lt_base :
    (Finset.univ : Finset (Spin n)).card < 2 ^ (n + 2) := by
  simp only [Finset.card_univ, Spin, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin]
  have hp : 0 < 2 ^ n := by positivity
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, pow_succ]
  omega

/-- The weighted cut partition function already contains the exact independent-set answer. -/
theorem partition_recovers_independent_sets :
    partitionFunction (amplifiedData H (n + 2)) /
      2 ^ ((n + 2) * (2 * m) + 1) = (independentAssignments H).card := by
  rw [amplified_partition]
  exact binary_half_top_digit Finset.univ (triangleScore H) (n + 2) (2 * m)
    (independentAssignments H).card spin_card_lt_base
    (fun p _ => triangleScore_le H p) (triangle_top_count H)

/-- One oracle value for the original proper-cluster count recovers #IndependentSet. -/
theorem cluster_count_recovers_independent_sets :
    let G := amplifiedData H (n + 2)
    ((properClusters G).card - (∑ i : Fin (n + 1), 2 ^ (incident G i).card)
      - m * 3 * (n + 2)) / 2 ^ (2 * (n + 2) * m + 2) =
        (independentAssignments H).card := by
  classical
  dsimp only
  let G := amplifiedData H (n + 2)
  have hc := exact_cluster_count G
  have hsub : (properClusters G).card -
      (∑ i : Fin (n + 1), 2 ^ (incident G i).card) - m * 3 * (n + 2) =
      2 * partitionFunction G := by omega
  change ((properClusters G).card - (∑ i : Fin (n + 1), 2 ^ (incident G i).card)
      - m * 3 * (n + 2)) / 2 ^ (2 * (n + 2) * m + 2) = _
  rw [hsub]
  have hden : 2 ^ (2 * (n + 2) * m + 2) =
      2 * 2 ^ ((n + 2) * (2 * m) + 1) := by
    rw [show 2 * (n + 2) * m + 2 = ((n + 2) * (2 * m) + 1) + 1 by ring,
      pow_succ]
    omega
  rw [hden, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  exact partition_recovers_independent_sets H

end SoftwiredCounting
