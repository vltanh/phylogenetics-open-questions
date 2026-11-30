import Alignment

/-! Reversing both strings and interchanging their roles proves the opposite
terminal-run inequality, with the same one-sided upper-bound argument. -/
namespace ParametricAlignment
open List Letter

def Block.flip (g : Block α) : Block α := ⟨g.bases.reverse, g.copies⟩

private theorem upper_append (B : Nat) (l r : List (Block α)) :
    upper B (l ++ r) = upper B l ++ upper B r := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [upper, ih, append_assoc]

private theorem lower_append (B : Nat) (l r : List (Block α)) :
    lower B (l ++ r) = lower B l ++ lower B r := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [lower, ih, append_assoc]

private theorem reverse_cores (B : Nat) (l : List (Block α)) :
    (lower B l).reverse ++ bars B = bars B ++ upper B (l.reverse.map Block.flip) ∧
    (upper B l).reverse ++ bars B = bars B ++ lower B (l.reverse.map Block.flip) := by
  induction l with
  | nil => simp [upper, lower]
  | cons g l ih =>
    constructor
    · simp only [lower, reverse_append, reverse_cons, map_append, map_cons, map_nil, upper_append]
      rw [append_assoc, append_assoc]
      rw [show (bars B : Word α).reverse = bars B by simp [bars], ih.1]
      simp [upper, leftPart, rightPart, Block.flip, map_reverse, append_assoc]
    · simp only [upper, reverse_append, reverse_cons, map_append, map_cons, map_nil, lower_append]
      rw [append_assoc]
      rw [show (bars B : Word α).reverse = bars B by simp [bars], ih.2]
      simp [lower, leftPart, rightPart, Block.flip, map_reverse, append_assoc]

private theorem reverse_mass (f : β → Nat) (z : List β) : mass f z.reverse = mass f z := by
  induction z with
  | nil => rfl
  | cons a l ih => simp [mass, reverse_cons, ih, Nat.add_comm]

private theorem flip_best (w : α → Nat) (s : Nat) (g : Block α) :
    best w s g.flip = best w s g := by
  simp [best, Block.flip, leftPart, map_reverse, reverse_mass]

private theorem flip_total (w : α → Nat) (s : Nat) (gs : List (Block α)) :
    total w s (gs.reverse.map Block.flip) = total w s gs := by
  have snoc (l : List (Block α)) (g : Block α) :
      total w s (l ++ [g]) = total w s l + best w s g := by
    induction l with
    | nil => simp [total]
    | cons a l ih => simp [total, ih, Nat.add_assoc]
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [reverse_cons, map_append, map_cons, map_nil, snoc, flip_best, ih, total, Nat.add_comm]

private theorem reverse_bound (w : α → Nat) (s B u t : Nat)
    (gs : List (Block α)) (hc : ∀ g ∈ gs, g.copies ≤ B) (z : Word α)
    (hx : z <+ upper B gs ++ bars u) (hy : z <+ lower B gs ++ bars t) :
    mass (weight w s) z ≤ total w s gs + (gs.length * B + u) * s := by
  let rev := gs.reverse.map Block.flip
  have hcap : ∀ g ∈ rev, g.copies ≤ B := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact hc a (List.mem_reverse.mp ha)
  have hr := reverse_cores B gs
  have ht := hy.reverse.append_right (bars B)
  have hb := hx.reverse.append_right (bars B)
  simp only [reverse_append, append_assoc] at ht hb
  rw [show (bars t : Word α).reverse = bars t by simp [bars], hr.1,
    ← append_assoc] at ht
  rw [show (bars u : Word α).reverse = bars u by simp [bars], hr.2,
    ← append_assoc] at hb
  have join (p q : Nat) : (bars p ++ bars q : Word α) = bars (p+q) :=
    replicate_append_replicate
  rw [join] at ht hb
  have h := prefixed_bound w s B (t+B) (u+B) rev hcap ht hb
  have hg := guards_lower B rev
  simp only [guards] at hg h
  simp only [mass_append, bars, mass_replicate, weight, indicator, reverse_mass, hg,
    Nat.mul_one, Nat.add_mul] at h
  simp only [rev, length_map, length_reverse, flip_total] at h
  rw [Nat.add_mul]
  omega

/-- Both relative orders of the terminal lengths are covered by a
single formula using the smaller terminal run. -/
theorem separator_formula_min (w : α → Nat) (s B u t : Nat)
    (gs : List (Block α)) (hc : ∀ g ∈ gs, g.copies ≤ B) :
    let X := upper B gs ++ bars u
    let Y := lower B gs ++ bars t
    let V := total w s gs + (gs.length * B + min u t) * s
    (∃ z, z <+ X ∧ z <+ Y ∧ mass (weight w s) z = V) ∧
      ∀ z, z <+ X → z <+ Y → mass (weight w s) z ≤ V := by
  dsimp only
  by_cases h : t ≤ u
  · simpa [Nat.min_eq_right h] using separator_formula w s B t u h gs hc
  have hut : u ≤ t := by omega
  rw [Nat.min_eq_left hut]
  obtain ⟨⟨v, hx, hy, hm⟩, _⟩ := separator_formula w s B u u (by omega) gs hc
  refine ⟨⟨v, hx, hy.trans (((replicate_sublist_replicate _).mpr hut).append_left _), hm⟩, ?_⟩
  intro z hx' hy'
  exact reverse_bound w s B u t gs hc z hx' hy'

end ParametricAlignment
