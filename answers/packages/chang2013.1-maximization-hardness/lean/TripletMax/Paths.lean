module

public import TripletMax.PathDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace TripletMax

open Finset
variable {w : Price} {H : Finset Clade} {A B C : Clade}

theorem safe_same (w : Price) (A : Clade) : safe w A A = 1 := by
  rw [safe, ite_eq_left rfl]

theorem safe_step (w : Price) (h : A ⊂ B) :
    safe w A B = ∑ x ∈ B \ A, stepCost w A B x := by
  rw [safe, ite_eq_right (Finset.ssubset_iff_subset_ne.mp h).2]
  exact sum_congr rfl fun x hx => by simp only [(mem_sdiff.mp hx).1, ↓reduceDIte, stepCost]

theorem safe_iff (w : Price) (h : A ⊂ B) :
    0 < safe w A B ↔
      ∃ x ∈ B \ A, (B.erase x = A ∨ w (B.erase x) = 0) ∧ 0 < safe w A (B.erase x) := by
  rw [safe_step w h, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  unfold stepCost
  split <;> simp_all

theorem ways_step (h : A ⊂ B) :
    ways A B = ∑ x ∈ B \ A, ways A (B.erase x) := by
  obtain ⟨y, hy⟩ : (B \ A).Nonempty := sdiff_nonempty.mpr h.2
  have pos := card_pos.mpr (show (B \ A).Nonempty from ⟨y,hy⟩)
  have eq (x : ℕ) (hx : x ∈ B \ A) :
      ways A (B.erase x) = ((B \ A).card - 1).factorial := by
    rw [ways, show B.erase x \ A = (B \ A).erase x from by
      ext z; simp [and_assoc], card_erase_of_mem hx]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
  change (B \ A).card.factorial = (B \ A).card * _
  generalize (B \ A).card = n at *
  cases n with
  | zero => omega
  | succ n => rfl

theorem split_paths (w : Price) (H : Finset Clade) (A B : Clade) :
    ∑ C ∈ between H A B, ways A C * safe w C B =
      ∑ x ∈ B \ A, ∑ C ∈ between H A B,
        if x ∈ B \ C then ways A C * stepCost w C B x else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro C hc
  obtain ⟨_, sub, lt⟩ := mem_filter.mp hc
  have filter_eq : (B \ A).filter (fun x => x ∈ B \ C) = B \ C := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨And.right, fun h => ⟨⟨h.1, fun y => h.2 (sub.1 y)⟩, h⟩⟩
  rw [← sum_filter, filter_eq, safe_step _ lt, mul_sum]

theorem last_blocker (p : Priced w H) (ab : A ⊆ B) (x : ℕ) (hx : x ∈ B \ A)
    (ih : ways A (B.erase x) = safe w A (B.erase x) +
      ∑ C ∈ between H A (B.erase x), ways A C * safe w C (B.erase x)) :
    ways A (B.erase x) = stepCost w A B x +
      ∑ C ∈ between H A B,
        if x ∈ B \ C then ways A C * stepCost w C B x else 0 := by
  obtain ⟨xb, xa⟩ := mem_sdiff.mp hx
  have left : A ⊆ B.erase x := subset_erase.mpr ⟨ab, xa⟩
  have right := erase_ssubset xb
  by_cases z : w (B.erase x) = 0
  · have eq : (between H A B).filter (fun C => x ∈ B \ C) =
        between H A (B.erase x) := by
      ext C
      simp only [between, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨ch, ac, cb⟩, _, nx⟩
        exact ⟨ch, ac, Finset.ssubset_iff_subset_ne.mpr
          ⟨subset_erase.mpr ⟨cb.1,nx⟩, fun e => (p C).mp ch (e.symm ▸ z)⟩⟩
      · rintro ⟨ch, ac, cb⟩
        exact ⟨⟨ch, ac, Finset.ssubset_of_subset_of_ssubset cb.1 right⟩,
          xb, (subset_erase.mp cb.1).2⟩
    rw [← sum_filter, eq]
    simpa only [stepCost, z, or_true, ↓reduceIte] using ih
  by_cases a : B.erase x = A
  · have vanish : ∀ C ∈ between H A B, x ∉ B \ C := by
      intro C hc h
      obtain ⟨_, ac, cb⟩ := mem_filter.mp hc
      exact ac.2 (a ▸ (subset_erase.mpr ⟨cb.1, (mem_sdiff.mp h).2⟩ : C ⊆ B.erase x))
    rw [sum_eq_zero (fun C hc => ite_eq_right (vanish C hc))]
    simp [ways, stepCost, a, safe_same]
  have mid : B.erase x ∈ between H A B :=
    mem_filter.mpr ⟨(p _).mpr z, Finset.ssubset_iff_subset_ne.mpr ⟨left, Ne.symm a⟩, right⟩
  rw [sum_eq_single_of_mem _ mid]
  · simp [stepCost, z, a, xb, safe_same]
  · intro C _ ne
    simp [stepCost, Ne.symm ne, z]

/-- `lem:paths` Last positive interior cluster decomposition. -/
theorem path_partition (p : Priced w H) (A B : Clade) (ab : A ⊆ B) :
    ways A B = safe w A B + ∑ C ∈ between H A B, ways A C * safe w C B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases eq : A = B
    · subst B
      have emp : between H A A = ∅ := by
        ext C
        simp only [between, mem_filter, notMem_empty, iff_false]
        exact fun h => h.2.1.2 h.2.2.1
      simp [ways, emp, safe_same]
    have lt := Finset.ssubset_iff_subset_ne.mpr ⟨ab, eq⟩
    rw [ways_step lt, safe_step _ lt, split_paths, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    exact last_blocker p ab _ hx (ih _ (erase_ssubset (mem_sdiff.mp hx).1)
      (subset_erase.mpr ⟨ab, (mem_sdiff.mp hx).2⟩))

end TripletMax
