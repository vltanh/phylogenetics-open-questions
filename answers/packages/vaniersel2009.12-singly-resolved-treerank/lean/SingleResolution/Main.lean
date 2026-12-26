module
public import SingleResolution.Defs

public section
namespace SingleResolution
open Finset

theorem single_subprofile_eq {X : Taxa} {A B : Profile} (ha : Single X A) (hb : Single X B)
    (subset : A ⊆ B) : A = B := by
  refine Finset.Subset.antisymm subset ?_
  rintro ⟨s, c⟩ member
  obtain ⟨inX, card, _⟩ := hb.1 (s,c) member
  obtain ⟨outgroup, hOutgroup, _⟩ := ha.2 s inX card
  have uniq := (hb.2 s inX card).unique member (subset hOutgroup)
  simpa [uniq] using hOutgroup

theorem reflected_single_profile {X : Taxa} {T R : Profile} {N : Network}
    (reflection : Reflects N X T) (singleT : Single X T) (singleR : Single X R)
    (fromSwitching : ∀ t ∈ R, N.displays t) : R = T := by
  apply single_subprofile_eq singleR singleT
  rintro ⟨leaves, outgroup⟩ present
  obtain ⟨inside, cardinal, member⟩ := singleR.1 (leaves, outgroup) present
  exact (reflection.2.2 leaves inside cardinal outgroup member).mpr (fromSwitching _ present)

theorem sn_laminar {X C D : Taxa} {T : Profile}
    (dense : Dense X T) (cX : C ⊆ X) (dX : D ⊆ X) (hC : SN T C)
    (hD : SN T D) : Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  classical
  by_contra! conflict
  obtain ⟨shared, sharedC, sharedD⟩ := Finset.not_disjoint_iff.mp conflict.1
  obtain ⟨left, leftC, leftD⟩ := Finset.not_subset.mp conflict.2.1
  obtain ⟨right, rightD, rightC⟩ := Finset.not_subset.mp conflict.2.2
  have sl : shared ≠ left := fun eq => leftD (eq ▸ sharedD)
  have sr : shared ≠ right := fun eq => rightC (eq ▸ sharedC)
  have lr : left ≠ right := fun eq => rightC (eq ▸ leftC)
  let triple : Taxa := {shared, left, right}
  have card : triple.card = 3 := by simp [triple, Finset.card_insert_of_notMem, sl, sr, lr]
  have within : triple ⊆ X := by
    intro x hx
    simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact cX sharedC
    · exact cX leftC
    · exact dX rightD
  have pairC : triple ∩ C = {shared, left} := by
    ext x
    simp only [Finset.mem_inter, triple, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl | rfl), present⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (rightC present)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, sharedC⟩
      · exact ⟨Or.inr (Or.inl rfl), leftC⟩
  have pairD : triple ∩ D = {shared, right} := by
    ext x
    simp only [Finset.mem_inter, triple, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl | rfl), present⟩
      · exact Or.inl rfl
      · exact False.elim (leftD present)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, sharedD⟩
      · exact ⟨Or.inr (Or.inr rfl), rightD⟩
  obtain ⟨outgroup, memTriple, inTable⟩ := dense.2 triple within card
  have outsideC := hC (triple, outgroup) inTable (by simp [pairC, sl])
  have outsideD := hD (triple, outgroup) inTable (by simp [pairD, sr])
  simp only [triple, Finset.mem_insert, Finset.mem_singleton] at memTriple
  rcases memTriple with rfl | rfl | rfl
  · exact outsideC sharedC
  · exact outsideC leftC
  · exact outsideD rightD

theorem level_le_total_rank (N : Network) : N.levelAtMost (Rank N) := by
  intro B subset _ _
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ subset

theorem side_bound (r sinks edges : ℕ) (sinkBound : sinks ≤ r)
    (edgeBound : edges ≤ 3 * r + sinks) : edges + sinks ≤ 5 * r := by
  omega

theorem box_threshold (width mass : ℕ) (positive : 0 < width)
    (large : 16 * width ^ 2 ≤ mass) :
    4 * mass < (mass / width) ^ 2 := by
  let q := mass / width
  have modBound : mass < (q + 1) * width := by
    have division : mass % width + width * q = mass := Nat.mod_add_div mass width
    have modLt := Nat.mod_lt mass positive
    rw [Nat.add_mul, one_mul, Nat.mul_comm q width]
    omega
  have lower : 16 * width ≤ q := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    simpa [pow_two, Nat.mul_assoc] using large
  have more : q + 1 ≤ 2 * q := by omega
  have small : 8 * width ≤ q := by omega
  have relation : 4 * ((q + 1) * width) ≤ q ^ 2 := calc
    _ ≤ 4 * ((2 * q) * width) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ more)
    _ = q * (8 * width) := by ring
    _ ≤ q * q := Nat.mul_le_mul_left _ small
    _ = q ^ 2 := by ring
  have strict := Nat.mul_lt_mul_of_pos_left modBound (by decide : 0 < 4)
  exact lt_of_lt_of_le strict relation

end SingleResolution
