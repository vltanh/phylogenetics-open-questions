module

public import ContactWindow.Defs

@[expose] public section

open Finset

namespace ContactWindow

private theorem grid_mem {L u v : ℕ} (hu : u < L) (hv : v < L) :
    (u * L + v, L ^ 2 + v * L + u) ∈ gridContacts L :=
  mem_image.mpr ⟨(⟨u, hu⟩, ⟨v, hv⟩), mem_univ _, rfl⟩

private theorem close_row {L d u v u' v' : ℕ} (hL : d + 2 ≤ L) (hu : u < u')
    (hv : v < L) (hclose : u' * L + v' ≤ u * L + v + d) :
    v' + 2 ≤ v ∧ u' ≤ u + 1 := by
  have hmul := Nat.mul_le_mul_right L (Nat.lt_iff_add_one_le.mp hu)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  constructor
  · omega
  · by_contra h
    have hmul := Nat.mul_le_mul_right L (show u + 2 ≤ u' by omega)
    rw [Nat.add_mul, Nat.two_mul] at hmul
    omega

private theorem close_grid_eq {L d u v u' v' : ℕ} (hL : d + 2 ≤ L)
    (hu : u < L) (hv : v < L) (hu' : u' < L) (hv' : v' < L)
    (h₁ : u * L + v ≤ u' * L + v' + d) (h₂ : u' * L + v' ≤ u * L + v + d)
    (h₃ : v * L + u ≤ v' * L + u' + d) (h₄ : v' * L + u' ≤ v * L + u + d) :
    u = u' ∧ v = v' := by
  have he : u = u' := by
    rcases lt_trichotomy u u' with h | h | h
    · have hgap := (close_row hL h hv h₂).1
      have hnear := (close_row hL (show v' < v by omega) hu' h₃).2
      omega
    · exact h
    · have hgap := (close_row hL h hv' h₁).1
      have hnear := (close_row hL (show v < v' by omega) hu h₄).2
      omega
  refine ⟨he, ?_⟩
  rcases lt_trichotomy v v' with h | h | h
  · have hgap := (close_row hL h hu h₄).1
    omega
  · exact h
  · have hgap := (close_row hL h hu' h₃).1
    omega

theorem grid_contacts_sparse_and_mixed (L k : ℕ) (hL : 2 * k + 2 ≤ L) :
    (∀ e ∈ gridContacts L, ∀ f ∈ gridContacts L, e ≠ f →
      e.1 + 2 * k < f.1 ∨ f.1 + 2 * k < e.1 ∨
        e.2 + 2 * k < f.2 ∨ f.2 + 2 * k < e.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) := by
  have hzero : 0 < L := by omega
  have hone : 1 < L := by omega
  have hlarge : L + 1 ≤ L ^ 2 := by
    have h := Nat.mul_le_mul_left L (show 2 ≤ L by omega)
    rw [pow_two, Nat.mul_two] at *
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hne
    obtain ⟨⟨u, v⟩, _, rfl⟩ := mem_image.mp he
    obtain ⟨⟨u', v'⟩, _, rfl⟩ := mem_image.mp hf
    by_contra hn
    push Not at hn
    dsimp only at hn hne
    obtain ⟨hu, hv⟩ := close_grid_eq hL u.isLt v.isLt u'.isLt v'.isLt
      hn.2.1 hn.1 (by omega) (by omega)
    exact hne (by simp only [hu, hv])
  · refine ⟨_, grid_mem hzero hzero, _, grid_mem hzero hone, ?_⟩
    simp
    omega
  · refine ⟨_, grid_mem hzero hone, _, grid_mem hone hzero, ?_⟩
    simp
    omega

end ContactWindow
