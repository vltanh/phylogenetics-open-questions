module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

namespace QuartetExcess
open scoped symmDiff

/-- The represented target is the XOR (symmetric difference) of the selected masks. -/
def xorMasks {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | m :: ms => m ∆ xorMasks ms

theorem xor_card_le {α : Type*} [DecidableEq α] (masks : List (Finset α))
    (degree : ∀ m ∈ masks, m.card ≤ 6) :
    (xorMasks masks).card ≤ 6*masks.length := by
  induction masks with
  | nil => simp [xorMasks]
  | cons m ms ih =>
    have hd := degree m (by simp)
    have ht := ih (fun t h => degree t (by simp [h]))
    have hs := Finset.card_le_card (Finset.symmDiff_subset_union (s := m) (t := xorMasks ms))
    have hu := Finset.card_union_le m (xorMasks ms)
    change (m ∆ xorMasks ms).card ≤ 6 * (ms.length+1)
    omega

/-- Both bit coordinates are selected at each vertex in the even-size support. -/
def heavyTarget (s : ℕ) : Finset (ℕ × Bool) :=
  (Finset.range (s-s%2)).product Finset.univ

theorem target_size (s : ℕ) : (heavyTarget s).card = 2*(s-s%2) := by
  simp [heavyTarget, Nat.mul_comm]

theorem target_even (s : ℕ) : Even (s-s%2) := by
  exact ⟨s/2, by omega⟩

/-- Any representation of this concrete span target requires at least this many
masks, independently of which representations the reduction encountered. -/
theorem target_rank_gain (s : ℕ) (masks : List (Finset (ℕ × Bool)))
    (rep : xorMasks masks = heavyTarget s) (degree : ∀ m ∈ masks, m.card ≤ 6) :
    (s-s%2+2)/3 ≤ masks.length := by
  have grow := xor_card_le masks degree
  rw [rep, target_size] at grow
  omega

/-- With integer score, rounding separately on each active component gives the
universal 1/147 guarantee; 3*excess is the integer g. -/
theorem component_round (s g : ℕ) (hs : 4 ≤ s) (bound : s-s%2 ≤ 48*g) :
    (s-s%2+47)/48 ≤ g ∧ s ≤ 49*g := by omega

theorem combined_round {ι : Type*} (parts : Finset ι) (s g : ι → ℕ)
    (hs : ∀ i ∈ parts, 4 ≤ s i) (bound : ∀ i ∈ parts, s i-(s i)%2 ≤ 48*g i) :
    (∑ i ∈ parts, s i) ≤ 49 * ∑ i ∈ parts, g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => (component_round _ _ (hs i hi) (bound i hi)).2

/-- In an unrooted five-leaf tree, a,b and c,d are its two cherries and e is
the leaf adjacent to the central internal vertex. For the pentagonal vote on
all leaves except i, either surviving cherry has to be symmetric about i. -/
def pentagonScore (a b c d _e : Fin 5) : ℕ := ∑ i : Fin 5,
  if (if i = a ∨ i = b then c+d else a+b) = 2*i then 1 else 0

theorem pentagon_bounds : ∀ a b c d e : Fin 5, [a,b,c,d,e].Nodup →
    1 ≤ pentagonScore a b c d e ∧ pentagonScore a b c d e ≤ 2 := by
  decide +kernel

theorem pentagon_attain : pentagonScore 0 1 2 3 4 = 2 := by decide +kernel

end QuartetExcess
