import LeastSymmetry.Pairing

namespace LeastSymmetry
open Finset
variable {α R : Type*} [DecidableEq α] [CommRing R]

def inventory (f : α → ℕ) (S : Finset α) (z : R) : R := ∑ a∈S, z^(f a)
def doubledInventory (f : α → ℕ) (S : Finset α) (z : R) : R := ∑ a∈S, z^(2*f a)
def pairInventory (f : α → ℕ) (S : Finset α) (z : R) : R :=
  ∑ q∈S.sym2, z^(pairScore f q)

/-- Adding a fresh child shape adds its diagonal root and one unordered pair
with each pre-existing shape. -/
theorem pairInventory_insert (f : α → ℕ) (S : Finset α) (a : α)
    (ha : a∉S) (z : R) :
    pairInventory f (insert a S) z =
      z^(2*f a+1) + z^(f a)*inventory f S z + pairInventory f S z := by
  classical
  have hd : Disjoint ((insert a S).image fun b => s(a,b)) S.sym2 := by
    apply Finset.disjoint_left.mpr
    intro q hq hqS
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact ha (Finset.mk_mem_sym2_iff.mp hqS).1
  unfold pairInventory
  rw [Finset.sym2_insert,Finset.sum_union hd]
  rw [Finset.sum_image (by
    intro x _ y _ hxy
    exact (Sym2.mkEmbedding a).injective hxy)]
  rw [Finset.sum_insert ha]
  have he : (∑ b∈S, z^(pairScore f s(a,b))) = z^(f a)*inventory f S z := by
    unfold inventory
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hab : a≠b := by rintro rfl; exact ha hb
    simp [pairScore_mk,hab,pow_add]
  rw [he]
  simp only [pairScore_mk,if_pos rfl,two_mul]

/-- Weighted unordered-square identity. Taking R=Z[X] and z=X proves the
symmetry generating-polynomial recurrence coefficient by coefficient. -/
theorem weighted_square (f : α → ℕ) (S : Finset α) (z : R) :
    2*pairInventory f S z =
      (inventory f S z)^2 + (2*z-1)*doubledInventory f S z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairInventory,inventory,doubledInventory]
  | @insert a S ha ih =>
    rw [pairInventory_insert f S a ha z]
    have hi : inventory f (insert a S) z = z^(f a)+inventory f S z := by
      simp [inventory,ha]
    have hd : doubledInventory f (insert a S) z = z^(2*f a)+doubledInventory f S z := by
      simp [doubledInventory,ha]
    rw [hi,hd]
    have hp : z^(2*f a)=(z^(f a))^2 := by rw [←pow_mul]; congr 1; omega
    rw [pow_succ,hp]
    linear_combination ih

/-- Unequal child size classes multiply their inventories. -/
theorem weighted_product {β : Type*} [DecidableEq β]
    (f : α → ℕ) (g : β → ℕ) (S : Finset α) (T : Finset β) (z : R) :
    (∑ p∈S×ˢT, z^(f p.1+g p.2)) = inventory f S z * inventory g T z := by
  simp only [Finset.sum_product,pow_add,inventory]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]

end LeastSymmetry
