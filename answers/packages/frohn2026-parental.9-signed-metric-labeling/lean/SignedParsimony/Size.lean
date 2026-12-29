module

public import SignedParsimony.UniformDefs
public import SignedParsimony.Topology

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def blocks (R : Finset Row) := ∑ r ∈ R, r.slots.card ^ 2

lemma join_bound {R T : Finset Row} {a b : ℕ}
    (h : blocks R ≤ a) (k : blocks T ≤ b) : blocks (R ∪ T) ≤ a + b := by
  unfold blocks at *
  refine le_trans ?_ (add_le_add h k)
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

lemma image_bound {α : Type} {s : Finset α} {g : α → Row} {n m : ℕ}
    (hs : s.card ≤ n) (hg : ∀ a ∈ s, (g a).slots.card ≤ m) :
    blocks (s.image g) ≤ n * m ^ 2 := by
  have h := sum_le_card_nsmul (s.image g) (fun r => r.slots.card ^ 2) (m ^ 2)
    (forall_mem_image.mpr fun a ha => Nat.pow_le_pow_left (hg a ha) _)
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_image_le.trans hs))

lemma degree_bound {N : Network} (b : N.Binary) {v : ℕ} (hv : v ∈ N.nodes.erase N.root) :
    (N.parents v).card ≤ 2 := by
  change N.inDegree v ≤ 2
  rcases b.2.2.2 _ (mem_erase.mp hv).2 (mem_erase.mp hv).1 with h|h <;> simp [h.1]

lemma marker_bound {S : Finset ℕ} (sub : S.Nonempty) (v : ℕ) :
    (markers S v).card + 1 ≤ 2 * S.card := by
  have h := card_pos.mpr sub
  have he : (markers S v).card ≤ S.card := card_image_le
  omega

/-- `lem:size` -/
theorem uniform_size (N : Network) (b : N.Binary) (S : Finset ℕ) (sub : S.Nonempty)
    (label : Character) :
    (∑ r ∈ rows N S label, r.slots.card ^ 2) ≤
      17 * N.nodes.card * S.card ^ 2 + 4 * N.nodes.card + 16 * N.nodes.card * S.card ∧
    (fees N S).card ≤ N.nodes.card * S.card := by
  have erase : (N.nodes.erase N.root).card ≤ N.nodes.card := card_erase_le
  have pair : ((N.nodes.erase N.root) ×ˢ S).card ≤ N.nodes.card * S.card := by
    rw [card_product]
    exact Nat.mul_le_mul_right _ erase
  have leaf : N.leaves.card ≤ N.nodes.card := card_filter_le _ _
  have n : 1 ≤ N.nodes.card := card_pos.mpr ⟨_,root_in N⟩
  refine ⟨?_,card_image_le.trans pair⟩
  unfold rows
  calc
    _ ≤ N.nodes.card * (2 * S.card) ^ 2 + N.nodes.card * (3 * S.card) ^ 2 +
        N.nodes.card * (2 * S.card) ^ 2 + N.nodes.card * 2 ^ 2 +
        N.nodes.card * S.card * 4 ^ 2 := by
      refine join_bound (join_bound (join_bound (join_bound ?_ (image_bound erase ?_))
        (image_bound leaf ?_)) (image_bound leaf ?_)) (image_bound pair ?_)
      · simp only [blocks,sum_singleton,Row.slots,card_disjSum,card_singleton]
        exact (Nat.pow_le_pow_left (marker_bound sub _) _).trans (Nat.le_mul_of_pos_left _ n)
      · intro v hv
        simp only [Row.slots,card_disjSum]
        have h : (capacities N S v).card ≤ 2 * S.card :=
          card_image_le.trans ((card_product _ _).le.trans
            (Nat.mul_le_mul_right _ (degree_bound b hv)))
        have hm : (markers S v).card ≤ S.card := card_image_le
        omega
      · intro v _
        simpa [Row.slots] using marker_bound sub v
      · intro v _
        simp [Row.slots]
      · rintro ⟨v,s⟩ hv
        simp only [introRow,Row.slots,card_disjSum,card_singleton]
        have hist : (history N v s).card ≤ 2 :=
          card_image_le.trans (degree_bound b (mem_product.mp hv).1)
        have := card_insert_le (.change v s) (history N v s)
        omega
    _ = _ := by ring

end SignedParsimony
