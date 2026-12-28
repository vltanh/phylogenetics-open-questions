module
public import Alloc.Bags
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem scarce {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K)
    (sx : Separate x 0 n)
    (available : ∀ a, 0 < a → a ≤ r → ∃ good : Strand → Prop,
      (∀ i, good (x i)) ∧ (∀ j, good (y j)) ∧
      ¬∃ z : Routes (Option K), Separate z (c.d a) (c.e a) ∧ ∀ i, good (z i)) :
    Full c x y := by
  intro a pos ar j
  obtain ⟨good,hx,hy,no⟩ := available a pos ar
  by_contra fail
  have free : ∀ i s, c.d a ≤ s → s ≤ c.e a → x i s ≠ y j s :=
    fun i s lo hi eq => fail ⟨i,s,lo,hi,eq⟩
  have last := c.sorted (a+1) (r+1) (by omega) le_rfl
  rw [c.finish] at last
  have sep : Separate x (c.d a) (c.e a) :=
    fun s _ hi => sx s (Nat.zero_le _) (hi.trans ((c.inside a pos ar).2.trans last))
  apply no
  refine ⟨_,augment x (y j) _ _ sep free,?_⟩
  intro i
  cases i with
  | none => exact hy j
  | some i => exact hx i

theorem frequency (s : Finset ℕ) (j h : ℕ) :
    (s.filter (fun i => i ≤ j ∧ j ≤ i+h)).card ≤ h+1 := by
  have sub : (s.filter (fun i => i ≤ j ∧ j ≤ i+h)) ⊆ Icc (j-h) j := by
    intro i hi
    obtain ⟨a,b⟩ := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by omega,a⟩
  apply (card_le_card sub).trans
  rw [Nat.card_Icc]
  omega

theorem join_count {T U V : Type} [DecidableEq U] [DecidableEq V] (s : Finset T)
    (windows : Finset U) (hints : Finset V) (block : T → U) (hint : T → V)
    (ok : ∀ t ∈ s, block t ∈ windows ∧ hint t ∈ hints)
    (inj : ∀ i ∈ s, ∀ j ∈ s, block i = block j → hint i = hint j → i = j) :
    s.card ≤ windows.card * hints.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun i => (block i,hint i))
  · exact fun i hi => mem_product.mpr (ok i hi)
  exact fun i hi j hj eq => inj i hi j hj (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem split_cost (b d e z w p q : ℕ)
    (plain : p ≤ e*(b*(2*z)+1)) (focus : q ≤ b*(d*(2*(w+2*z)+1))) :
    p+q ≤ 2*d*b*w + (e*(2*b+1)+5*d*b)*(z+1) := by
  refine (Nat.add_le_add plain focus).trans ?_
  apply le_of_le_of_eq (Nat.le_add_right _ (e*(2*b+z)+d*b*(z+4)))
  ring

theorem local_row (b h d r G f base same total : ℕ)
    (first : base ≤ G*f)
    (bound : total ≤ (2*d*r*h)*b*same + d * (1+r*b)*base) :
    total ≤ (2*d*r*h)*b*same + (d*(1+r*b)*G)*f := by
  rw [mul_assoc (d * (1 + r * b))]
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ first) _)

end Alloc
