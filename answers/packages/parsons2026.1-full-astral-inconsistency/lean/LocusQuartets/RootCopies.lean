module

public import LocusQuartets.RootTags
public import LocusQuartets.RootAnchor
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace LocusQuartets.Root

/-- The chosen lineage for each species, in order x, y, z, w.
Distinct species may be represented in the same lineage. -/
abbrev Pick := ℕ × ℕ × ℕ × ℕ

def copies (p : Pattern) (m : ℕ) : Finset Pick :=
  lineages (m &&& p.x) ×ˢ lineages (m &&& p.y) ×ˢ
  lineages (m &&& p.z) ×ˢ lineages (m &&& p.w)

/-- Restrict the carrier sets to the chosen copies. Tags of the original
genealogy remain fixed when scoring this choice. -/
def marked (u : Pick) : Pattern :=
  ⟨2^u.1, 2^u.2.1, 2^u.2.2.1, 2^u.2.2.2, fun _ _ => false⟩

def hits (u : Pick) (m : ℕ) := colors (marked u) m

private theorem sum_four {i j k l : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 1) :
    i+j+k+l = 4 ↔ i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by omega

private theorem present_bound (m k : ℕ) : present m k ≤ 1 := by
  unfold present
  split <;> omega

theorem colors_full (p : Pattern) (m : ℕ) :
    colors p m = 4 ↔ 0 < size (m &&& p.x) ∧ 0 < size (m &&& p.y) ∧
      0 < size (m &&& p.z) ∧ 0 < size (m &&& p.w) := by
  have one (c : ℕ) : present m c = 1 ↔ 0 < size (m &&& c) := by
    rw [← lineages_card, Finset.card_pos, lineages_nonempty]
    simp [present, Nat.pos_iff_ne_zero]
  rw [colors, sum_four (present_bound _ _) (present_bound _ _)
    (present_bound _ _) (present_bound _ _), one, one, one, one]

theorem copies_card (p : Pattern) (m : ℕ) (hm : colors p m = 4) :
    (copies p m).card = choices p m := by
  obtain ⟨hx,hy,hz,hw⟩ := (colors_full p m).mp hm
  simp only [copies, Finset.card_product, lineages_card, choices,
    max_eq_right (Nat.succ_le_of_lt hx), max_eq_right (Nat.succ_le_of_lt hy),
    max_eq_right (Nat.succ_le_of_lt hz), max_eq_right (Nat.succ_le_of_lt hw), Nat.mul_assoc]

theorem choices_pos (p : Pattern) (m : ℕ) : 0 < choices p m := by
  unfold choices
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)

theorem mem_copies (p : Pattern) (m : ℕ) (u : Pick) :
    u ∈ copies p m ↔ (u.1 ∈ lineages m ∧ u.1 ∈ lineages p.x) ∧
      (u.2.1 ∈ lineages m ∧ u.2.1 ∈ lineages p.y) ∧
      (u.2.2.1 ∈ lineages m ∧ u.2.2.1 ∈ lineages p.z) ∧
      (u.2.2.2 ∈ lineages m ∧ u.2.2.2 ∈ lineages p.w) := by
  simp only [copies, Finset.mem_product, lineages_inter, Finset.mem_inter]

theorem copies_full {p : Pattern} {m : ℕ} {u : Pick} (h : u ∈ copies p m) :
    colors p m = 4 := by
  simp only [copies, Finset.mem_product] at h
  rw [colors_full]
  simp only [← lineages_card, Finset.card_pos]
  exact ⟨⟨_,h.1⟩, ⟨_,h.2.1⟩, ⟨_,h.2.2.1⟩, ⟨_,h.2.2.2⟩⟩

theorem present_single (m i : ℕ) :
    present m (2^i) = if i ∈ lineages m then 1 else 0 := by
  have hi : lineages (2^i) = {i} := by simp [lineages]
  simp only [present, beq_iff_eq, ← bit_disjoint, hi, Finset.disjoint_singleton_right, ite_not]

theorem hits_zero (u : Pick) (a : ℕ) :
    hits u a = 0 ↔ u.1 ∉ lineages a ∧ u.2.1 ∉ lineages a ∧
      u.2.2.1 ∉ lineages a ∧ u.2.2.2 ∉ lineages a := by
  simp [hits, colors, marked, present_single, and_assoc]

theorem hits_add (u : Pick) {a b : ℕ} (hd : Disjoint (lineages a) (lineages b)) :
    hits u (a ||| b) = hits u a + hits u b := by
  have one (i : ℕ) : present (a ||| b) (2^i) = present a (2^i) + present b (2^i) := by
    simp only [present_single, lineages_union, Finset.mem_union]
    by_cases hi : i ∈ lineages a
    · simp only [hi, Finset.disjoint_left.mp hd hi, true_or, ite_true, ite_false, Nat.add_zero]
    · simp only [hi, false_or, ite_false, Nat.zero_add]
  simp only [hits, colors, marked, one]
  omega

theorem hits_bound (u : Pick) (a : ℕ) : hits u a ≤ 4 := colors_le _ _

theorem copies_drop {p : Pattern} {a b : ℕ} {u : Pick}
    (hd : Disjoint (lineages a) (lineages b)) :
    u ∈ copies p a ↔ u ∈ copies p (a ||| b) ∧ hits u b = 0 := by
  have one (i m : ℕ) :
      (i ∈ lineages a ∧ i ∈ lineages m) ↔
      (i ∈ lineages (a ||| b) ∧ i ∈ lineages m) ∧ i ∉ lineages b := by
    rw [lineages_union, Finset.mem_union]
    exact ⟨fun h => ⟨⟨.inl h.1,h.2⟩,Finset.disjoint_left.mp hd h.1⟩,
      fun h => ⟨h.1.1.resolve_right h.2,h.1.2⟩⟩
  rw [mem_copies, one, one, one, one, mem_copies, hits_zero]
  tauto

/-- At a speciation no focal species occurs on both sides. -/
def Separate (p : Pattern) (a b : ℕ) :=
  colors p (a ||| b) = colors p a + colors p b

namespace Separate

variable {p : Pattern} {a b e : ℕ} {u : Pick}

theorem swap (h : Separate p a b) : Separate p b a := by
  rw [Separate, Nat.or_comm, Nat.add_comm]
  exact h

private theorem one (a b c : ℕ) :
    present (a ||| b) c ≤ present a c + present b c ∧
    (present (a ||| b) c = present a c + present b c ↔ a &&& c = 0 ∨ b &&& c = 0) := by
  by_cases ha : a &&& c = 0 <;> by_cases hb : b &&& c = 0 <;>
    simp [present, Nat.and_or_distrib_right, Nat.or_eq_zero_iff, ha, hb]

theorem iff :
    Separate p a b ↔
    (a &&& p.x = 0 ∨ b &&& p.x = 0) ∧ (a &&& p.y = 0 ∨ b &&& p.y = 0) ∧
    (a &&& p.z = 0 ∨ b &&& p.z = 0) ∧ (a &&& p.w = 0 ∨ b &&& p.w = 0) := by
  have hx := one a b p.x
  have hy := one a b p.y
  have hz := one a b p.z
  have hw := one a b p.w
  rw [← hx.2, ← hy.2, ← hz.2, ← hw.2]
  unfold Separate colors
  omega

theorem union (h : Separate p (a ||| b) e) :
    Separate p a e ∧ Separate p b e := by
  simp only [iff, Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at *
  tauto

theorem combine (h : Separate p a b) (he : Separate p a e) :
    Separate p a (b ||| e) := by
  simp only [iff, Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at *
  tauto

theorem product (h : Separate p a b) :
    choices p (a ||| b) = choices p a * choices p b := by
  have this (c : ℕ) (hc : a &&& c = 0 ∨ b &&& c = 0) :
      max 1 (size ((a ||| b) &&& c)) =
        max 1 (size (a &&& c)) * max 1 (size (b &&& c)) := by
    have hzero : size 0 = 0 := by decide
    rcases hc with ha|hb <;> simp [Nat.and_or_distrib_right, *]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := iff.mp h
  simp only [choices, this _ h₁, this _ h₂, this _ h₃, this _ h₄]
  ac_rfl

theorem selected (h : Separate p a b) (hu : u ∈ copies p (a ||| b)) :
    hits u a = colors p a ∧ pairing (marked u) a = pairing p a := by
  have this (i c : ℕ) (hc : a &&& c = 0 ∨ b &&& c = 0)
      (hi : i ∈ lineages (a ||| b) ∧ i ∈ lineages c) :
      present a (2^i) = present a c := by
    rw [present_single]
    rw [lineages_union, Finset.mem_union] at hi
    by_cases ha : a &&& c = 0
    · have hn : i ∉ lineages a := fun h' => Finset.disjoint_left.mp
        ((bit_disjoint a c).mpr ha) h' hi.2
      rw [ite_eq_right hn]
      simp [present, ha]
    · have hn : i ∉ lineages b := fun h' => Finset.disjoint_left.mp
        ((bit_disjoint b c).mpr (hc.resolve_left ha)) h' hi.2
      rw [ite_eq_left (hi.1.resolve_right hn)]
      simp [present, ha]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := iff.mp h
  obtain ⟨u₁,u₂,u₃,u₄⟩ := (mem_copies p _ u).mp hu
  simp only [hits, colors, pairing, marked, this _ _ h₁ u₁, this _ _ h₂ u₂,
    this _ _ h₃ u₃, this _ _ h₄ u₄, and_self]

end Separate

end LocusQuartets.Root
