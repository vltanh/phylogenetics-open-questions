module

public import LocusQuartets.RootCuts

@[expose] public section

namespace LocusQuartets.Root

theorem choices_eq (p : Pattern) (m : ℕ) :
    choices p m = max 1 (lineages m ∩ lineages p.x).card *
      max 1 (lineages m ∩ lineages p.y).card *
      max 1 (lineages m ∩ lineages p.z).card *
      max 1 (lineages m ∩ lineages p.w).card := by
  simp only [choices, ← lineages_inter, lineages_card]

private theorem present_union (a b c : ℕ) :
    present (a ||| b) c ≤ present a c + present b c ∧
    (present (a ||| b) c = present a c + present b c ↔
      Disjoint (lineages a) (lineages c) ∨ Disjoint (lineages b) (lineages c)) := by
  rw [bit_disjoint, bit_disjoint]
  by_cases ha : a &&& c = 0 <;> by_cases hb : b &&& c = 0 <;>
    simp [present, Nat.and_or_distrib_right, Nat.or_eq_zero_iff, ha, hb]

theorem spec_iff (p : Pattern) (a b : ℕ) :
    spec p a b = true ↔
      (Disjoint (lineages a) (lineages p.x) ∨ Disjoint (lineages b) (lineages p.x)) ∧
      (Disjoint (lineages a) (lineages p.y) ∨ Disjoint (lineages b) (lineages p.y)) ∧
      (Disjoint (lineages a) (lineages p.z) ∨ Disjoint (lineages b) (lineages p.z)) ∧
      (Disjoint (lineages a) (lineages p.w) ∨ Disjoint (lineages b) (lineages p.w)) ∧
      p.hidden a b = false ∧ p.hidden b a = false := by
  have hx := present_union a b p.x
  have hy := present_union a b p.y
  have hz := present_union a b p.z
  have hw := present_union a b p.w
  simp only [spec, colors, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.or_eq_false_iff, ← hx.2, ← hy.2, ← hz.2, ← hw.2]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨by omega, by omega, by omega, by omega, h⟩
  · rintro ⟨h₁,h₂,h₃,h₄,he⟩
    exact ⟨by omega, he⟩

private theorem singleton_ok {A B : Finset ℕ} (h : Disjoint A B) (i : ℕ) :
    Disjoint A {i} ∨ Disjoint B {i} := by
  by_cases hi : i ∈ A
  · exact Or.inr (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp h hi))
  · exact Or.inl (Finset.disjoint_singleton_right.mpr hi)

private theorem pair_ok {A B : Finset ℕ} (h : Disjoint A B) (i j : ℕ) :
    Disjoint A {i,j} ∨ Disjoint B {i,j} ↔
      (i ∈ A → j ∉ B) ∧ (i ∈ B → j ∉ A) := by
  have hi : i ∈ A → i ∉ B := fun ha => Finset.disjoint_left.mp h ha
  have hj : j ∈ A → j ∉ B := fun ha => Finset.disjoint_left.mp h ha
  simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  tauto

private theorem bit_iff (a i : ℕ) :
    (a &&& 2^i != 0) = true ↔ i ∈ lineages a := by
  rw [bne_iff_ne, Ne, ← bit_disjoint]
  have hi : lineages (2^i) = {i} := by simp [lineages]
  rw [hi, Finset.disjoint_singleton_right, not_not]

/-- Each daughter conflicts with its own focal mother and with the sister
mother, even when the latter supplies no mark to the quartet. -/
theorem spec_doubles {a b : ℕ} (h : Disjoint (lineages a) (lineages b)) :
    spec doubles a b = true ↔
      (1 ∈ lineages a → 0 ∉ lineages b ∧ 6 ∉ lineages b) ∧
      (1 ∈ lineages b → 0 ∉ lineages a ∧ 6 ∉ lineages a) ∧
      (3 ∈ lineages a → 2 ∉ lineages b ∧ 7 ∉ lineages b) ∧
      (3 ∈ lineages b → 2 ∉ lineages a ∧ 7 ∉ lineages a) := by
  have h3 : lineages 3 = {1,0} := by decide +kernel
  have h12 : lineages 12 = {3,2} := by decide +kernel
  have h16 : lineages 16 = {4} := by decide +kernel
  have h32 : lineages 32 = {5} := by decide +kernel
  have bits (x : ℕ) : (x &&& 2 != 0) = true ↔ 1 ∈ lineages x := bit_iff x 1
  have bits' (x : ℕ) : (x &&& 8 != 0) = true ↔ 3 ∈ lineages x := bit_iff x 3
  have ext (x : ℕ) : (x &&& 64 != 0) = true ↔ 6 ∈ lineages x := bit_iff x 6
  have ext' (x : ℕ) : (x &&& 128 != 0) = true ↔ 7 ∈ lineages x := bit_iff x 7
  simp only [spec_iff, doubles, h3, h12, h16, h32, singleton_ok h, pair_ok h,
    true_and, Bool.eq_false_iff, Ne, Bool.or_eq_true, Bool.and_eq_true, bits, bits', ext, ext']
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩
    exact ⟨fun ha => ⟨h₁ ha, fun hb => h₅ (.inl ⟨ha,hb⟩)⟩,
      fun hb => ⟨h₂ hb, fun ha => h₆ (.inl ⟨hb,ha⟩)⟩,
      fun ha => ⟨h₃ ha, fun hb => h₅ (.inr ⟨ha,hb⟩)⟩,
      fun hb => ⟨h₄ hb, fun ha => h₆ (.inr ⟨hb,ha⟩)⟩⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨⟨fun ha => (h₁ ha).1, fun hb => (h₂ hb).1⟩,
      ⟨fun ha => (h₃ ha).1, fun hb => (h₄ hb).1⟩, ?_, ?_⟩
    · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
      · exact (h₁ ha).2 hb
      · exact (h₃ ha).2 hb
    · rintro (⟨hb,ha⟩|⟨hb,ha⟩)
      · exact (h₂ hb).2 ha
      · exact (h₄ hb).2 ha

/-- In the common-daughter pattern, either focal mother or the unmarked
mother is sufficient for a duplication across the cut. -/
theorem spec_central {a b : ℕ} (h : Disjoint (lineages a) (lineages b)) :
    spec central a b = true ↔
      (0 ∈ lineages a → 1 ∉ lineages b ∧ 2 ∉ lineages b ∧ 5 ∉ lineages b) ∧
      (0 ∈ lineages b → 1 ∉ lineages a ∧ 2 ∉ lineages a ∧ 5 ∉ lineages a) := by
  have h3 : lineages 3 = {0,1} := by decide +kernel
  have h5 : lineages 5 = {0,2} := by decide +kernel
  have h8 : lineages 8 = {3} := by decide +kernel
  have h16 : lineages 16 = {4} := by decide +kernel
  have bits (x : ℕ) : (x &&& 1 != 0) = true ↔ 0 ∈ lineages x := bit_iff x 0
  have ext (x : ℕ) : (x &&& 32 != 0) = true ↔ 5 ∈ lineages x := bit_iff x 5
  simp only [spec_iff, central, h3, h5, h8, h16, singleton_ok h, pair_ok h,
    true_and, Bool.eq_false_iff, Ne, Bool.and_eq_true, bits, ext]
  tauto

end LocusQuartets.Root
