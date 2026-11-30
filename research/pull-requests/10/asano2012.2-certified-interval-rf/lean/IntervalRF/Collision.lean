module

public import IntervalRF.Defs
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A shared random leaf weight gives an order-independent additive fingerprint. -/
def fingerprint (w : α → G) (A : Finset α) : G := ∑ x ∈ A, w x

/-- All seeds on which the two distinct clusters collide. -/
def collisionSeeds (A B : Finset α) : Finset (α → G) :=
  Finset.univ.filter fun w => fingerprint w A = fingerprint w B

/-- Fixing every coordinate but a leaf in `A \ B` makes a collision seed unique. -/
theorem collision_seed_unique (A B : Finset α) (x : α) (hxA : x ∈ A) (hxB : x ∉ B)
    (u v : α → G) (hu : fingerprint u A = fingerprint u B)
    (hv : fingerprint v A = fingerprint v B)
    (hrest : ∀ y, y ≠ x → u y = v y) : u = v := by
  have hAe : ∑ y ∈ A.erase x, u y = ∑ y ∈ A.erase x, v y := by
    apply Finset.sum_congr rfl
    intro y hy
    exact hrest y (Finset.mem_erase.mp hy).1
  have hBe : fingerprint u B = fingerprint v B := by
    apply Finset.sum_congr rfl
    intro y hy
    exact hrest y (by intro h; exact hxB (h ▸ hy))
  have hAu : fingerprint u A = (∑ y ∈ A.erase x, u y) + u x :=
    (Finset.sum_erase_add A u hxA).symm
  have hAv : fingerprint v A = (∑ y ∈ A.erase x, v y) + v x :=
    (Finset.sum_erase_add A v hxA).symm
  have hsame : fingerprint u A = fingerprint v A := hu.trans (hBe.trans hv.symm)
  rw [hAu, hAv, hAe] at hsame
  have hpoint : u x = v x := add_left_cancel hsame
  funext y
  by_cases hy : y = x
  · simpa [hy] using hpoint
  · exact hrest y hy

/-- At most a `1 / |G|` fraction of seeds collide, for every finite additive group. -/
theorem collision_seed_bound (A B : Finset α) (hne : A ≠ B) :
    (collisionSeeds (G := G) A B).card * Fintype.card G ≤ Fintype.card (α → G) := by
  classical
  have oneSided (A B : Finset α) (x : α) (hxA : x ∈ A) (hxB : x ∉ B) :
      (collisionSeeds (G := G) A B).card * Fintype.card G ≤ Fintype.card (α → G) := by
    let restrict : {w // w ∈ collisionSeeds (G := G) A B} → ({y : α // y ≠ x} → G) :=
      fun w y => w.val y.val
    have hir : Function.Injective restrict := by
      intro u v huv
      apply Subtype.ext
      apply collision_seed_unique A B x hxA hxB u.val v.val
      · exact (Finset.mem_filter.mp u.property).2
      · exact (Finset.mem_filter.mp v.property).2
      · intro y hy
        exact congrFun huv ⟨y, hy⟩
    have hcard := Fintype.card_le_of_injective restrict hir
    have hsplit := Fintype.card_congr (Equiv.piSplitAt x (fun _ : α => G))
    simp only [Fintype.card_prod] at hsplit
    calc
      (collisionSeeds (G := G) A B).card * Fintype.card G
          ≤ Fintype.card ({y : α // y ≠ x} → G) * Fintype.card G := by
            exact Nat.mul_le_mul_right _ (by simpa using hcard)
      _ = Fintype.card (α → G) := by
        rw [mul_comm]
        exact hsplit.symm
  by_cases hsub : A ⊆ B
  · obtain ⟨x, hxB, hxA⟩ := Finset.not_subset.mp (fun hba => hne (Finset.Subset.antisymm hsub hba))
    have hsym : collisionSeeds (G := G) A B = collisionSeeds (G := G) B A := by
      ext w
      simp [collisionSeeds, eq_comm]
    rw [hsym]
    exact oneSided B A x hxB hxA
  · obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp hsub
    exact oneSided A B x hxA hxB

end IntervalRF

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Ordered pairs of different clusters. Using ordered pairs avoids any parity convention. -/
def differentPairs (S : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (S ×ˢ S).filter fun pair => pair.1 ≠ pair.2

/-- A seed is bad when at least one pair of different input clusters collides. -/
def badSeeds (S : Finset (Finset α)) : Finset (α → G) :=
  (differentPairs S).biUnion fun pair => collisionSeeds pair.1 pair.2

/-- The bad-seed definition is exactly the failure of injectivity on the input support. -/
theorem not_mem_badSeeds_iff (S : Finset (Finset α)) (w : α → G) :
    w ∉ badSeeds (G := G) S ↔ Set.InjOn (fingerprint w) (S : Set (Finset α)) := by
  classical
  simp only [badSeeds, Finset.mem_biUnion, differentPairs, Finset.mem_filter,
    Finset.mem_product, collisionSeeds, Finset.mem_univ, true_and, not_exists, not_and]
  constructor
  · intro h A hA B hB heq
    by_contra hne
    exact h (A, B) ⟨⟨hA, hB⟩, hne⟩ heq
  · intro h pair hpair heq
    exact hpair.2 (h hpair.1.1 hpair.1.2 heq)

/-- Union bound in finite counting form, without a probability-library assumption. -/
theorem bad_seed_bound (S : Finset (Finset α)) :
    (badSeeds (G := G) S).card * Fintype.card G ≤
      S.card * S.card * Fintype.card (α → G) := by
  classical
  calc
    (badSeeds (G := G) S).card * Fintype.card G
        ≤ (∑ pair ∈ differentPairs S,
            (collisionSeeds (G := G) pair.1 pair.2).card) * Fintype.card G := by
              exact Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ pair ∈ differentPairs S,
        (collisionSeeds (G := G) pair.1 pair.2).card * Fintype.card G := by
          rw [Finset.sum_mul]
    _ ≤ ∑ _pair ∈ differentPairs S, Fintype.card (α → G) := by
          apply Finset.sum_le_sum
          intro pair hpair
          exact collision_seed_bound pair.1 pair.2 (Finset.mem_filter.mp hpair).2
    _ = (differentPairs S).card * Fintype.card (α → G) := by simp
    _ ≤ S.card * S.card * Fintype.card (α → G) := by
          apply Nat.mul_le_mul_right
          exact (Finset.card_filter_le _ _).trans (by simp)

/-- Choosing a group with at least twice the squared support size leaves at least half
of all random seeds collision-free. -/
theorem at_most_half_bad (S : Finset (Finset α))
    (hq : 2 * (S.card * S.card) ≤ Fintype.card G) :
    2 * (badSeeds (G := G) S).card ≤ Fintype.card (α → G) := by
  classical
  by_cases hempty : S = ∅
  · simp [hempty, badSeeds, differentPairs]
  · have hpos : 0 < S.card * S.card := Nat.mul_pos (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hempty))
        (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hempty))
    have hmul : (2 * (badSeeds (G := G) S).card) * (S.card * S.card) ≤
        Fintype.card (α → G) * (S.card * S.card) := by
      calc
        (2 * (badSeeds (G := G) S).card) * (S.card * S.card)
            = (badSeeds (G := G) S).card * (2 * (S.card * S.card)) := by
                simp [mul_assoc, mul_comm, mul_left_comm]
        _ ≤ (badSeeds (G := G) S).card * Fintype.card G := Nat.mul_le_mul_left _ hq
        _ ≤ S.card * S.card * Fintype.card (α → G) := bad_seed_bound S
        _ = Fintype.card (α → G) * (S.card * S.card) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- The finite counting version of the geometric retry tail. -/
theorem retry_tail_bound (S : Finset (Finset α)) (t : ℕ)
    (hq : 2 * (S.card * S.card) ≤ Fintype.card G) :
    2 ^ t * (badSeeds (G := G) S).card ^ t ≤ (Fintype.card (α → G)) ^ t := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (at_most_half_bad S hq) t

end IntervalRF
