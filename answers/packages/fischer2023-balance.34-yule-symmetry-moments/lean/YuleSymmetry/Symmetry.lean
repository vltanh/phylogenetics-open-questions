module

public import YuleSymmetry.Histories
import all YuleSymmetry.Defs

public section
namespace YuleSymmetry

/-- The recursive code detects isomorphism of the unordered shapes. -/
theorem Shape.code_eq_iff_unorderedIso (t u : Shape) :
    t.code = u.code ↔ t.unorderedIso u := by
  induction t generalizing u with
  | leaf =>
      cases u <;> simp [Shape.code, Shape.unorderedIso]
  | fork l r hl hr =>
      cases u with
      | leaf => simp [Shape.code, Shape.unorderedIso]
      | fork a b =>
          simp only [Shape.code, Shape.unorderedIso, ← hl, ← hr]
          constructor
          · intro h
            obtain ⟨hmin, hmax⟩ := Nat.pair_eq_pair.mp (Nat.add_right_cancel h)
            omega
          · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
            · rw [h₁, h₂]
            · rw [h₁, h₂, min_comm, max_comm]

theorem Shape.size_of_unorderedIso {t u : Shape} (h : t.unorderedIso u) : t.size = u.size := by
  induction t generalizing u with
  | leaf => cases u <;> simp_all [Shape.unorderedIso, Shape.size]
  | fork l r hl hr =>
      cases u with
      | leaf => simp [Shape.unorderedIso] at h
      | fork a b =>
          simp only [Shape.unorderedIso] at h
          rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · simp only [Shape.size, hl h₁, hr h₂]
          · simp only [Shape.size, hl h₁, hr h₂, Nat.add_comm]

theorem Shape.join_sym_of_size_ne (l r : Shape) (h : l.size ≠ r.size) :
    (l.join r).sym = l.sym + r.sym := by
  have hcode : l.code ≠ r.code := fun he => h (Shape.size_of_unorderedIso
    ((Shape.code_eq_iff_unorderedIso l r).mp he))
  unfold Shape.join
  split
  · simp [Shape.sym, hcode]
  · simp [Shape.sym, hcode.symm, Nat.add_comm]

/-- At a node with unequal daughter sizes, replacing one daughter by another
of its size changes the symmetry count exactly by the daughter's change. -/
theorem Shape.protected_join_difference (l l' r : Shape)
    (hsize : l.size = l'.size) (h : l.size ≠ r.size) :
    ((l'.join r).sym : ℤ) - ((l.join r).sym : ℤ) = (l'.sym : ℤ) - (l.sym : ℤ) := by
  rw [l.join_sym_of_size_ne r h, l'.join_sym_of_size_ne r (hsize ▸ h)]
  push_cast
  ring

theorem equal_child_binomial (s : ℤ) (k : ℕ) :
    (2*s+1)^k = ∑ l ∈ Finset.range (k+1), (k.choose l : ℤ) * 2^l * s^l := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_pow]
  ring

end YuleSymmetry
