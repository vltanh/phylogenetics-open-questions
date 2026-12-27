module
public import Alloc.Exchange
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem count {K T E C : Type} [Fintype K] [DecidableEq E] [DecidableEq C]
    (w : Price) (n : ℕ) (s : Finset T) (ends : Finset E) (cells : Finset C)
    (key : T → E) (part : T → C) (x : T → Routes K) (time : T → ℝ)
    (keys : ∀ i ∈ s, key i ∈ ends) (cover : ∀ i ∈ s, part i ∈ cells)
    (boundaries : ∀ i ∈ s, ∀ j ∈ s, key i = key j →
      sites (x i) 0 = sites (x j) 0 ∧ sites (x i) n = sites (x j) n)
    (opt : ∀ i ∈ s, Strong w (time i) n (x i))
    (unique : ∀ i ∈ s, ∀ j ∈ s, key i = key j →
      (∀ z, z < n → arcs (x i) z = arcs (x j) z) → i = j)
    (tests : ∀ i ∈ s, ∀ j ∈ s, part i = part j → ∃ r, ∃ c : Cuts n r, ∃ pt,
      Full c (x i) (x j) ∧ Contacts c (x i) (x j) pt ∧
      Checks w (time i) (time j) c (x i) (x j) pt
        (Fintype.card K * Fintype.card K + 1)) :
    s.card ≤ ends.card * cells.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun i => (key i,part i))
  · exact fun i hi => mem_product.mpr ⟨keys i hi,cover i hi⟩
  intro i hi j hj eq
  have ke : key i = key j := congrArg Prod.fst eq
  obtain ⟨r,c,pt,full,select,check⟩ := tests i hi j hj (congrArg Prod.snd eq)
  obtain ⟨l,g⟩ := boundaries i hi j hj ke
  exact unique i hi j hj ke (agreement w _ _ c _ _ pt _ (opt i hi) (opt j hj)
    full select check (Nat.lt_succ_self _) l g)

theorem window_cost {I J : Type} [DecidableEq J] (s : Finset I) (pay : I → Finset J)
    (cover : Finset J) (extra : I → ℕ) (base b h d r same total : ℕ)
    (sub : ∀ i ∈ s, pay i ⊆ cover)
    (freq : ∀ j ∈ cover, (s.filter (fun i => j ∈ pay i)).card ≤ h)
    (occ : cover.card ≤ 2 * b * same)
    (windows : s.card ≤ base * b) (localBound : ∀ i ∈ s, extra i ≤ r * ((pay i).card + 1))
    (refine : total ≤ d * (base + ∑ i ∈ s, extra i)) :
    total ≤ (2*d*r*h)*b*same + d * (1+r*b)*base := by
  have price := (charged s pay cover h sub freq).trans (Nat.mul_le_mul_right h occ)
  have all : ∑ i ∈ s, extra i ≤ r * (2*b*same*h + base*b) := by
    refine (sum_le_sum localBound).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add price windows)
  refine refine.trans ?_
  calc
    _ ≤ d * (base + r * (2*b*same*h + base*b)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left all _)
    _ = _ := by ring

theorem overlay {T : Type} [DecidableEq T] (pool : Finset T) (live : T → ℕ → Prop)
    (n : ℕ) (steady : ∀ i ∈ pool, ConvexOnSteps (live i)) :
    (pool.biUnion (fun i => flips (live i) n)).card ≤ pool.card * 2 :=
  card_biUnion_le_card_mul _ _ _ (fun i hi => variation _ _ (steady i hi))

theorem active {T : Type} [DecidableEq T] (pool : Finset T) (live : T → ℕ → Prop)
    (n a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) (i : T) (hi : i ∈ pool)
    (same : ∀ s, a ≤ s → s < b → s ∉ pool.biUnion (fun j => flips (live j) n)) :
    live i a ↔ live i b := by
  induction b,ab using Nat.le_induction with
  | base => exact Iff.rfl
  | succ b l ih =>
    rw [ih (by omega) (fun s h g => same s h (by omega))]
    by_contra ne
    exact same b l (by omega)
      (mem_biUnion.mpr ⟨i,hi,(flip_mem (live i) n b).mpr ⟨by omega,ne⟩⟩)

end Alloc
