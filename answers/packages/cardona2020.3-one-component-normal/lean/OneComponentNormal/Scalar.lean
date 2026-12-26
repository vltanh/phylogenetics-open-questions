module

public import OneComponentNormal.Relabel
public import OneComponentNormal.SplitCount
public import OneComponentNormal.MarkProfiles

@[expose] public section

namespace OneComponentNormal.Core

open scoped BigOperators

/-- A cardinality-only arithmetic step, with one binomial factor for each label split. -/
def scalarStep (F : ℕ → ℕ → ℕ → ℕ) (o s d : ℕ) : ℕ :=
  (if o = 1 ∧ s = 0 ∧ d = 0 then 1 else 0) + s * F o (s - 1) d +
    ∑ a ∈ Finset.Ico 1 o, (o - 1).choose (a - 1) *
      (∑ b ∈ Finset.range (s + 1), s.choose b *
        (∑ l ∈ Finset.range (d + 1), d.choose l *
          (∑ r ∈ Finset.range (d - l + 1), (d - l).choose r *
            (F a (b + (d - l - r)) l * F (o - a) (s - b + (d - l - r)) r))))

@[simp] theorem scalarCount_zero (s d : ℕ) : scalarCount 0 s d = 0 := by
  unfold scalarCount
  rw [count_eq_profileCount]
  simp

theorem singleMarks_profile (S D : Finset ℕ) (hSD : Disjoint S D) :
    singleMarks (S.val + D.val + D.val) = S := by
  ext x
  rw [mem_singleMarks]
  have hn : x ∈ S → x ∉ D := fun hx => Finset.disjoint_left.mp hSD hx
  simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val]
  split_ifs <;> simp_all

theorem profile_marks_eq_zero (S D : Finset ℕ) :
    S.val + D.val + D.val = 0 ↔ S.card = 0 ∧ D.card = 0 := by
  constructor
  · intro h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_zero, Finset.card_val] at hc
    omega
  · rintro ⟨hs, hd⟩
    rw [Finset.card_eq_zero.mp hs, Finset.card_eq_zero.mp hd]
    rfl

/-- Every root-single deletion has the same compressed child count. -/
theorem sum_singleMarks_scalar (U S D : Finset ℕ) (hSD : Disjoint S D) :
    ∑ x ∈ singleMarks (S.val + D.val + D.val),
      profileCount U ((S.val + D.val + D.val).erase x) =
        S.card * scalarCount U.card (S.card - 1) D.card := by
  rw [singleMarks_profile S D hSD]
  calc
    _ = ∑ _x ∈ S, scalarCount U.card (S.card - 1) D.card := by
      apply Finset.sum_congr rfl
      intro x hx
      have he : (S.val + D.val + D.val).erase x =
          (S.erase x).val + D.val + D.val := by
        rw [Multiset.erase_add_left_pos _ (Multiset.mem_add.mpr (Or.inl hx)),
          Multiset.erase_add_left_pos _ hx]
        rfl
      rw [he, ← count_eq_profileCount,
        count_eq_scalarCount _ _ _ (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hSD),
        Finset.card_erase_of_mem hx]
    _ = _ := by simp

/-- Every labelled root decomposition compresses to the same scalar arithmetic step. -/
theorem count_eq_scalarStep (U S D : Finset ℕ) (hSD : Disjoint S D) :
    count U S D = scalarStep scalarCount U.card S.card D.card := by
  let f : ℕ → ℕ := fun a =>
    ∑ b ∈ Finset.range (S.card + 1), S.card.choose b *
      (∑ l ∈ Finset.range (D.card + 1), D.card.choose l *
        (∑ r ∈ Finset.range (D.card - l + 1), (D.card - l).choose r *
          (scalarCount a (b + (D.card - l - r)) l *
            scalarCount (U.card - a) (S.card - b + (D.card - l - r)) r)))
  have hfork :
      (∑ p ∈ leafSplits U ×ˢ markSplits (S.val + D.val + D.val),
        profileCount p.1 p.2 * profileCount (U \ p.1) (S.val + D.val + D.val - p.2)) =
      ∑ a ∈ Finset.Ico 1 U.card, (U.card - 1).choose (a - 1) * f a := by
    rw [Finset.sum_product]
    calc
      _ = ∑ A ∈ leafSplits U, f A.card := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [sum_markSplits_encode S D hSD]
        calc
          _ = ∑ p ∈ markCodes S D,
              scalarCount A.card (p.1.card + (D.card - p.2.1.card - p.2.2.card)) p.2.1.card *
              scalarCount (U.card - A.card)
                (S.card - p.1.card + (D.card - p.2.1.card - p.2.2.card)) p.2.2.card := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [profileCount_encodeMarks A S D hSD p hp,
              profileCount_complement_encodeMarks (U \ A) S D hSD p hp,
              Finset.card_sdiff_of_subset ((mem_leafSplits U A).mp hA).1]
          _ = f A.card := sum_markCodes_apply_card S D
            (fun b l r => scalarCount A.card (b + (D.card - l - r)) l *
              scalarCount (U.card - A.card) (S.card - b + (D.card - l - r)) r)
      _ = _ := sum_leafSplits_apply_card U f
  rw [count_eq_profileCount, profileCount_recurrence, sum_singleMarks_scalar U S D hSD, hfork]
  simp only [scalarStep, profile_marks_eq_zero, f]

/-- The complete three-parameter binomial recurrence for every nonnegative profile size. -/
theorem scalarCount_recurrence (o s d : ℕ) :
    scalarCount o s d = scalarStep scalarCount o s d := by
  change count (Finset.range o) (Finset.range s)
    ((Finset.range d).map ⟨fun x => s + x, fun _ _ h => Nat.add_left_cancel h⟩) = _
  have hSD : Disjoint (Finset.range s)
      ((Finset.range d).map ⟨fun x => s + x, fun _ _ h => Nat.add_left_cancel h⟩) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hy
    have hx' : x < s := Finset.mem_range.mp hx
    change s + y = x at he
    omega
  simpa using count_eq_scalarStep (Finset.range o) (Finset.range s)
    ((Finset.range d).map ⟨fun x => s + x, fun _ _ h => Nat.add_left_cancel h⟩) hSD

end OneComponentNormal.Core
