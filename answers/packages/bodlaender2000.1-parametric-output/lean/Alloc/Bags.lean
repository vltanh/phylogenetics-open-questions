module
public import Alloc.Rate
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem overlap {V P : Type} (bags : ℕ → Finset V) (x : ℕ → V → P)
    (interval : ∀ z, ConvexOnSteps (fun i => z ∈ bags i))
    (agree : ∀ i z, z ∈ bags i → z ∈ bags (i+1) → x i z = x (i+1) z)
    (a b : ℕ) (z : V) (ha : z ∈ bags a) (hb : z ∈ bags b) :
    x a z = x b z := by
  have forward (s t : ℕ) (st : s ≤ t) (hs : z ∈ bags s) (ht : z ∈ bags t) :
      x s z = x t z := by
    induction t,st using Nat.le_induction with
    | base => rfl
    | succ t low ih =>
      have h := interval z s t (t+1) low (by omega) hs ht
      exact (ih h).trans (agree t z h ht)
  rcases le_total a b with le | le
  · exact forward a b le ha hb
  · exact (forward b a le hb ha).symm

theorem allocation {V P I : Type} [Fintype I] (bags : ℕ → Finset V) (x : ℕ → V → P)
    (interval : ∀ z, ConvexOnSteps (fun i => z ∈ bags i))
    (agree : ∀ i z, z ∈ bags i → z ∈ bags (i+1) → x i z = x (i+1) z)
    (rep : V → ℕ) (cover : ∀ z, z ∈ bags (rep z))
    (l r : I → V) (owner : I → ℕ) (hl : ∀ i, l i ∈ bags (owner i))
    (hr : ∀ i, r i ∈ bags (owner i)) (price : I → P → P → ℝ → ℝ) (t : ℝ) :
    ∑ i, price i (x (owner i) (l i)) (x (owner i) (r i)) t =
      ∑ i, price i (x (rep (l i)) (l i)) (x (rep (r i)) (r i)) t := by
  apply sum_congr rfl
  intro i _
  rw [overlap bags x interval agree _ _ _ (hl i) (cover (l i)),
    overlap bags x interval agree _ _ _ (hr i) (cover (r i))]

theorem lattice {I T : Type} [Fintype I] (s : Finset T)
    (r : I → ℕ) (a : T → I → ℕ) (height : T → ℝ) (sample : T → ℝ)
    (h base : ℝ) (scope : ∀ x ∈ s, ∀ i, a x i ≤ r i)
    (win : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (base + h * (∑ i, a x i : ℕ)) * sample x + height x <
      (base + h * (∑ i, a y i : ℕ)) * sample x + height y) :
    s.card ≤ (∑ i, r i) + 1 := by
  suffices s.card ≤ (range ((∑ i, r i) + 1)).card by simpa using this
  apply card_le_card_of_injOn (fun x => ∑ i, a x i)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (sum_le_sum (fun i _ => scope x hx i)))
  intro x hx y hy eq
  by_contra ne
  have h1 := win x hx y hy ne
  have h2 := win y hy x hx (Ne.symm ne)
  change ∑ i, a x i = ∑ i, a y i at eq
  rw [eq] at h1 h2
  exact (not_lt_of_ge (le_of_lt (lt_of_add_lt_add_left h1))) (lt_of_add_lt_add_left h2)

theorem penalty {T : Type} (real : T → Prop) (costs : T → ℝ) (limit : ℝ)
    (ban : ∀ x, ¬real x → limit ≤ costs x)
    (a : T) (cheap : costs a < limit) (x : T) (win : ∀ y, costs x ≤ costs y) :
    real x := by
  by_contra bad
  exact (not_lt_of_ge (ban x bad)) ((win a).trans_lt cheap)

end Alloc
