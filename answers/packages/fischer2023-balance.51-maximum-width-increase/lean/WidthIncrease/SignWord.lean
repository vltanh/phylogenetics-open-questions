module

public import WidthIncrease.TreeBounds
import all WidthIncrease.Defs

public noncomputable section
namespace WidthIncrease

theorem Tree.signs_length (t : Tree) (d : ℕ) : (t.signs d).length = t.level d := by
  induction t generalizing d with
  | leaf => cases d <;> simp [Tree.signs, Tree.level]
  | fork l r hl hr => cases d <;> simp [Tree.signs, Tree.level, hl, hr]

theorem Tree.signs_sum (t : Tree) (d : ℕ) :
    (t.signs d).sum = (t.level (d+1) : ℤ) - t.level d := by
  induction t generalizing d with
  | leaf => cases d <;> simp [Tree.signs, Tree.level]
  | fork l r hl hr =>
      cases d with
      | zero => norm_num [Tree.signs, Tree.level]
      | succ d =>
          simp only [Tree.signs, Tree.level, List.sum_append, Int.natCast_add, hl, hr]
          ring

theorem Tree.signs_is_block (t : Tree) (d : ℕ) (hd : d ≤ t.height) :
    ∃ i, i + t.level d ≤ (bfsWord t).length ∧
      ((bfsWord t).drop i).take (t.level d) = t.signs d := by
  obtain ⟨l, r, he⟩ := List.append_of_mem
    (List.mem_range.mpr (show d < t.height+1 by omega))
  let before := l.flatMap t.signs
  let after := r.flatMap t.signs
  have hw : bfsWord t = before ++ (t.signs d ++ after) := by
    simp [bfsWord, he, before, after]
  refine ⟨before.length, ?_, ?_⟩
  · simp [hw, t.signs_length]
  · rw [hw, List.drop_left, ← t.signs_length, List.take_left]

theorem blockScale_ge_block (w : List ℤ) (i k : ℕ) (hk : 0 < k)
    (hik : i+k ≤ w.length) :
    max 0 ((((w.drop i).take k).sum : ℝ) / Real.sqrt k) ≤ blockScale w := by
  let indices : Set ℕ := Set.Icc 0 w.length
  let value : ℕ × ℕ → ℝ := fun p =>
    max 0 ((((w.drop p.1).take p.2).sum : ℝ) / Real.sqrt p.2)
  let S : Set ℝ := {x | ∃ a b : ℕ, 0 < b ∧ a+b ≤ w.length ∧ x = value (a,b)}
  change value (i,k) ≤ sSup S
  have hS : S ⊆ value '' (indices ×ˢ indices) := by
    intro x hx
    obtain ⟨a,b,_,hab,rfl⟩ := hx
    have ha : a ∈ indices := ⟨Nat.zero_le _, by omega⟩
    have hb : b ∈ indices := ⟨Nat.zero_le _, by omega⟩
    exact ⟨(a,b), Set.mem_prod.mpr ⟨ha,hb⟩, rfl⟩
  have hf : indices.Finite := Set.finite_Icc _ _
  exact le_csSup ((((hf.prod hf).image value).subset hS).bddAbove) ⟨i,k,hk,hik,rfl⟩

theorem tree_bounds (t : Tree) (ht : 2 ≤ t.size) :
    t.width - 1 ≤ t.height * t.gain ∧
    (t.gain : ℝ) ≤ blockScale (bfsWord t) * Real.sqrt t.width := by
  refine ⟨width_le_height_gain t, ?_⟩
  obtain ⟨⟨d, hd, he⟩, _⟩ := signed_gain t ht
  obtain ⟨i, hi, hblock⟩ := t.signs_is_block d (by omega)
  have hg := t.gain_pos ht
  have hnext := t.level_succ_le d
  have hlevel : 0 < t.level d := by omega
  have hsign : ((t.signs d).sum : ℝ) = t.gain := by
    rw [t.signs_sum, ← he, Int.cast_natCast]
  have H := blockScale_ge_block (bfsWord t) i (t.level d) hlevel hi
  rw [hblock, hsign] at H
  have hs : 0 < Real.sqrt (t.level d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hlevel)
  have hu : (t.gain : ℝ) / Real.sqrt (t.level d : ℝ) ≤ blockScale (bfsWord t) :=
    (le_max_right _ _).trans H
  have hn : 0 ≤ blockScale (bfsWord t) := (le_max_left _ _).trans H
  have hw : t.level d ≤ t.width := Finset.le_sup (f := t.level)
    (Finset.mem_range.mpr (by omega))
  calc
    (t.gain : ℝ) ≤ blockScale (bfsWord t) * Real.sqrt (t.level d) := (div_le_iff₀ hs).mp hu
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hw)) hn

end WidthIncrease
