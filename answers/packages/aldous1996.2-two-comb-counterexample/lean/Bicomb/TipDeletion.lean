module

public import Bicomb.Shape
public import Bicomb.OrderWords

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

def branchValue (x : Labels) (h : Hierarchy) : ℝ :=
  if branching x h then 1 else 0

namespace Represents

variable {x : Labels} {h : Hierarchy} {l r : List ℕ}

/-- Deleting a subset of the left arm preserves the opposite arm. -/
theorem remove_left (hr : Represents x h l r) {c : Labels} (hc : c ⊆ l.toFinset)
    (hc' : c.card < x.card) :
    ∃ t, Represents (x \ c) (restrictTree h (x \ c)) t r ∧ t.length = l.length - c.card := by
  have hs : (x \ c).Nonempty := Finset.sdiff_nonempty.mpr fun k =>
    (Nat.not_le_of_lt hc') (Finset.card_le_card k)
  let keep := fun a : ℕ => decide (a ∈ x \ c)
  have hr' : r.filter keep = r := by
    apply List.filter_eq_self.mpr
    intro a ha
    have ha' := List.mem_toFinset.mpr ha
    have hx : a ∈ x := hr.2.2.2.1 ▸ Finset.mem_union_right l.toFinset ha'
    exact decide_eq_true (Finset.mem_sdiff.mpr ⟨hx, fun h' =>
      Finset.disjoint_left.mp hr.2.2.1 (hc h') ha'⟩)
  have hl : (l.filter keep).toFinset = l.toFinset \ c := by
    ext a
    have hsub : a ∈ l.toFinset → a ∈ x := fun ha =>
      hr.2.2.2.1 ▸ Finset.mem_union_left r.toFinset ha
    simp only [List.mem_toFinset, List.mem_filter, keep, decide_eq_true_eq, Finset.mem_sdiff]
    exact ⟨fun ⟨ha, _, h'⟩ => ⟨ha, h'⟩, fun ⟨ha, h'⟩ => ⟨ha, hsub (List.mem_toFinset.mpr ha), h'⟩⟩
  have hu : (l.filter keep).toFinset ∪ r.toFinset = x \ c := by
    rw [hl, ← hr.2.2.2.1]
    have hd : Disjoint r.toFinset c := hr.2.2.1.symm.mono_right hc
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨by rintro (⟨ha,hb⟩ | ha)
              · exact ⟨Or.inl ha,hb⟩
              · exact ⟨Or.inr ha, Finset.disjoint_left.mp hd ha⟩,
           by rintro ⟨ha|ha, hb⟩
              · exact Or.inl ⟨ha,hb⟩
              · exact Or.inr ha⟩
  have hg := restrict_markedWord l r (x \ c) (by
    rw [hr.2.2.2.1, Finset.inter_eq_right.mpr Finset.sdiff_subset]
    exact hs)
  rw [tree_markedWord, tree_markedWord, hr.2.2.2.2, hr'] at hg
  refine ⟨l.filter keep, ⟨hr.1.filter _, hr.2.1, ?_, hu, hg.symm⟩, ?_⟩
  · rw [hl]
    exact hr.2.2.1.mono_left Finset.sdiff_subset
  · rw [← List.toFinset_card_of_nodup (hr.1.filter keep), hl, Finset.card_sdiff_of_subset hc,
      List.toFinset_card_of_nodup hr.1]

/-- Conditional on the arm that loses a tip, its size determines both new statistics. -/
theorem sum_tips (hr : Represents x h l r) (hn : 2 ≤ x.card)
    (f : Labels → Hierarchy → ℝ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ {y k t u}, Represents y k t u → f y k = g t.length u.length) :
    (∑ a ∈ x, f (x \ {a}) (restrictTree h (x \ {a}))) =
      l.length * g (l.length-1) r.length + r.length * g (r.length-1) l.length := by
  have part {l r : List ℕ} (hr : Represents x h l r) :
      (∑ a ∈ l.toFinset, f (x \ {a}) (restrictTree h (x \ {a}))) =
        (l.length : ℝ) * g (l.length-1) r.length := by
    calc
      _ = ∑ _a ∈ l.toFinset, g (l.length-1) r.length := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨t, ht, hlen⟩ := hr.remove_left (Finset.singleton_subset_iff.mpr ha)
          (by rw [Finset.card_singleton]; omega)
        rw [hf ht, hlen, Finset.card_singleton]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hr.1]
  conv_lhs => arg 1; rw [← hr.2.2.2.1]
  rw [Finset.sum_union hr.2.2.1, part hr, part hr.swap]

end Represents

private def bv (a b : ℕ) : ℝ := if 2 ≤ a ∧ 2 ≤ b then 1 else 0

private def uv (i a b : ℕ) : ℝ :=
  if 2 ≤ a ∧ 2 ≤ b then (if a = i then 1 else 0) + (if b = i then 1 else 0) else 0

private theorem loss (a b : ℕ) :
    (a : ℝ) * bv (a-1) b + b * bv (b-1) a =
      (a + (b : ℝ)) * bv a b - 2 * uv 2 a b := by
  unfold bv uv
  split_ifs <;> first | omega | (try subst_vars); ring

private theorem shift_arm (a b i : ℕ) (hi : 2 ≤ i) (hn : i+3 ≤ a+b) :
    (a : ℝ) * uv i (a-1) b + b * uv i (b-1) a =
      ((i : ℝ) + 1) * uv (i+1) a b + (a + (b : ℝ) - i) * uv i a b := by
  unfold uv
  split_ifs <;> first | omega | ((try subst a); (try subst b); push_cast; ring)

theorem tip_loss {x h l r} (hr : Represents x h l r) (hn : 4 ≤ x.card) :
    (∑ a ∈ x, branchValue (x \ {a}) (restrictTree h (x \ {a}))) =
      (x.card : ℝ) * branchValue x h - 2 * sides 2 x h := by
  rw [hr.sum_tips (by omega) branchValue bv (by
    intro y k t u hu
    simp only [branchValue, branching_iff hu, bv]), hr.size, Nat.cast_add, sides_eq hr,
    branchValue, branching_iff hr]
  by_cases htop : 2 ≤ l.length ∧ 2 ≤ r.length <;>
    simpa only [bv, uv, ite_eq_left, ite_eq_right, htop] using loss l.length r.length

theorem tip_shift {x h l r} (hr : Represents x h l r) (i : ℕ)
    (hi : 2 ≤ i) (hn : i+3 ≤ x.card) :
    (∑ a ∈ x, sides i (x \ {a}) (restrictTree h (x \ {a}))) =
      ((i : ℝ)+1) * sides (i+1) x h + (x.card - (i : ℝ)) * sides i x h := by
  rw [hr.sum_tips (by omega) (sides i) (uv i) (by
    intro y k t u hu
    exact sides_eq hu i), hr.size, Nat.cast_add, sides_eq hr, sides_eq hr]
  exact shift_arm _ _ i hi (hr.size ▸ hn)

end Bicomb
