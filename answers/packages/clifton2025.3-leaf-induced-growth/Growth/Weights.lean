module
public import Growth.Deck
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth
open Finset

/-- A raw weight for each code and for the empty outcome. -/
structure Weights where
  h : ℕ
  val : ℕ → ℕ

def weight (a : Weights) : ℕ → ℕ
  | 0 => a.h
  | n+1 => min (a.val (Nat.unpair n).1) (a.val (Nat.unpair n).2)

def score (a : Weights) (B : Finset ℕ) : ℕ := a.h + ∑ k ∈ B, weight a k

@[simp] theorem weight_fork (a : Weights) (x y) :
    weight a (fork x y) = min (a.val x) (a.val y) := by
  simp only [fork, weight, Nat.unpair_pair]
  rcases le_total x y with h|h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, min_comm]

def extend (I J : Finset ℕ) (a : Weights) : Weights :=
  let g := ∑ s ∈ J, a.val s
  ⟨g+a.h, fun s => g + if s ∈ I ∩ J then 0 else a.val s⟩

def keep (A : Finset ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide ((Nat.unpair n).1 ∉ A ∧ (Nat.unpair n).2 ∉ A)

@[simp] theorem keep_fork (A : Finset ℕ) (u v) :
    keep A (fork u v) = true ↔ u ∉ A ∧ v ∉ A := by
  simp only [keep, fork, Nat.unpair_pair, decide_eq_true_eq]
  rcases le_total u v with h|h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, and_comm]

theorem weight_extend (I J : Finset ℕ) (a : Weights) (k : ℕ) :
    weight (extend I J a) k = (∑ s ∈ J, a.val s) +
       if keep (I ∩ J) k then weight a k else 0 := by
  cases k with
  | zero => simp [weight, extend, keep]
  | succ n =>
    simp only [weight, extend, keep, decide_eq_true_eq]
    split_ifs <;> simp_all

theorem sum_union_nat (A B : Finset ℕ) (w : ℕ → ℕ) :
    ∑ s ∈ A ∪ B, w s ≤ (∑ s ∈ A, w s) + ∑ s ∈ B, w s := by
  have h : (∑ k ∈ A ∪ B, w k) + (∑ k ∈ A ∩ B, w k) = _ := Finset.sum_union_inter
  omega

/-- Weighted attachment, counting coincident old restrictions only once. -/
theorem attachment (I J : Finset ℕ) (B : Tree) (a : Weights)
    (side : ∀ s ∈ J, s ≠ 0 → weight a s ≤ a.val s) :
    score a (merge J (deck B)) ≤ score (extend I J a) (deck B) := by
  let D := deck B
  let R := D.filter (fun k => keep (I ∩ J) k)
  let P := (J ×ˢ D).image (fun q => fork q.1 q.2)
  have cover : merge J D ⊆ (R ∪ J.erase 0) ∪ P := by
    intro k hk
    rcases mem_merge.mp hk with hj|hb|⟨u,hu,v,hv,rfl⟩
    · by_cases hz : k = 0
      · subst k
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨leaf_mem B,rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hz,hj⟩))
    · by_cases hkeep : keep (I ∩ J) k
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,hkeep⟩))
      · rcases deck_cases hb with rfl|⟨u,v,rfl⟩
        · exact (hkeep rfl).elim
        · simp only [keep_fork, not_and_or, not_not] at hkeep
          rcases children_mem hb with ⟨hu,hv⟩
          apply mem_union_right
          rcases hkeep with h|h
          · exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨(mem_inter.mp h).2,hv⟩,rfl⟩
          · exact mem_image.mpr ⟨(v,u),mem_product.mpr ⟨(mem_inter.mp h).2,hu⟩,fork_comm _ _⟩
    · exact mem_union_right _ (mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩)
  have pure : ∑ k ∈ J.erase 0, weight a k ≤ ∑ k ∈ J, a.val k := by
    apply le_trans (Finset.sum_le_sum (fun k hk => side k (mem_erase.mp hk).2 (mem_erase.mp hk).1))
    exact Finset.sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; omega)
  have cross : ∑ k ∈ P, weight a k ≤ D.card * ∑ s ∈ J, a.val s := by
    calc
      _ ≤ ∑ q ∈ J ×ˢ D, weight a (fork q.1 q.2) := Finset.sum_image_le_of_nonneg (by intros; omega)
      _ ≤ ∑ q ∈ J ×ˢ D, a.val q.1 := Finset.sum_le_sum (by intros; simp)
      _ = _ := by rw [Finset.sum_product]; simp [Finset.mul_sum]
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := weight a) cover (by intros; omega)
  have h₁ := sum_union_nat (R ∪ J.erase 0) P (weight a)
  have h₂ := sum_union_nat R (J.erase 0) (weight a)
  change a.h + _ ≤ (extend I J a).h + ∑ k ∈ D, weight (extend I J a) k
  simp only [weight_extend, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  change a.h + _ ≤ (∑ s ∈ J, a.val s) + a.h + _
  rw [← Finset.sum_filter]
  change a.h + (∑ k ∈ merge J D, weight a k) ≤ (∑ s ∈ J, a.val s) + a.h + (D.card * (∑ s ∈ J, a.val s) + ∑ k ∈ R, weight a k)
  omega

theorem split_bound (a : Weights) (h : ∀ s, a.val s ≤ a.h) (A B : Finset ℕ) :
    score a (merge A B) ≤ a.h * (A.card + 1) * (B.card + 1) := by
  have hw : ∀ k, weight a k ≤ a.h := by
    rintro (_|n)
    · exact le_rfl
    · exact (min_le_left ..).trans (h _)
  have hc : (merge A B).card ≤ A.card + B.card + A.card*B.card := by
    unfold merge
    grw [Finset.card_union_le, Finset.card_union_le, Finset.card_image_le, Finset.card_product]
  calc
    _ ≤ a.h + ∑ _k ∈ merge A B, a.h := Nat.add_le_add_left (Finset.sum_le_sum fun k _ => hw k) _
    _ ≤ a.h + (A.card+B.card+A.card*B.card)*a.h := by simp; gcongr
    _ = _ := by ring
end LeafGrowth
