module
public import SparseQuest.Model

@[expose] public noncomputable section
namespace SparseQuest
open Finset

private lemma nested {α : Type*} [DecidableEq α] (A B q : Finset α)
    (left : (A ∩ q).card = 2 ∧ (q \ A).card = 2)
    (right : (B ∩ q).card = 2 ∧ (q \ B).card = 2) (h : A ⊆ B) :
    ({A ∩ q, q \ A} : Resolution α) = {B ∩ q, q \ B} := by
  have l : A ∩ q = B ∩ q := eq_of_subset_of_card_le
    (inter_subset_inter h (Subset.refl q)) (by rw [left.1, right.1])
  have r : q \ B = q \ A := eq_of_subset_of_card_le
    (sdiff_subset_sdiff (Subset.refl q) h) (by rw [left.2, right.2])
  rw [l, r]

theorem compatible_restrictions {α : Type*} [DecidableEq α] (A B q : Finset α)
    (u v : Resolution α) (h : ¬ Conflict A B) (ha : restrictSplit A q = some u)
    (hb : restrictSplit B q = some v) : u = v := by
  unfold restrictSplit at ha hb
  split at ha
  · rename_i left
    split at hb
    · rename_i right
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      by_cases ab : A ⊆ B
      · exact nested A B q left right ab
      by_cases ba : B ⊆ A
      · exact (nested B A q right left ba).symm
      have disj (i : α) (hi : i ∈ A) (hj : i ∈ B) : False :=
        h ⟨sdiff_nonempty.mpr ab, sdiff_nonempty.mpr ba, i, mem_inter.mpr ⟨hi, hj⟩⟩
      have l : A ∩ q = q \ B := by
        apply eq_of_subset_of_card_le _ (by rw [left.1, right.2])
        intro i hi
        obtain ⟨ai, qi⟩ := mem_inter.mp hi
        exact mem_sdiff.mpr ⟨qi, disj i ai⟩
      have r : B ∩ q = q \ A := by
        apply eq_of_subset_of_card_le _ (by rw [right.1, left.2])
        intro i hi
        obtain ⟨bi, qi⟩ := mem_inter.mp hi
        exact mem_sdiff.mpr ⟨qi, fun ai => disj i ai bi⟩
      rw [l, r, pair_comm]
    · contradiction
  · contradiction

theorem anchorWitness {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (A B : Split α) (inV : r ∈ V)
    (validA : ValidSplit V r A) (validB : ValidSplit V r B)
    (cross : Conflict A B) :
    ∃ q ⊆ V, q.card = 4 ∧ r ∈ q ∧ Witnesses q A B := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, z, hz⟩ := cross
  obtain ⟨ax, bx⟩ := mem_sdiff.mp hx
  obtain ⟨by', ay⟩ := mem_sdiff.mp hy
  obtain ⟨az, bz⟩ := mem_inter.mp hz
  have ar := validA.2.1
  have br := validB.2.1
  have rx : r ≠ x := by grind
  have ry : r ≠ y := by grind
  have rz : r ≠ z := by grind
  have xy : x ≠ y := by grind
  have xz : x ≠ z := by grind
  have yz : y ≠ z := by grind
  let q : Finset α := {r, x, y, z}
  refine ⟨q, ?_, ?_, by simp [q], ?_⟩
  · simp [q, insert_subset_iff, inV, validA.1 ax, validB.1 by', validA.1 az]
  · simp [q, rx, ry, rz, xy, xz, yz]
  have l : A ∩ q = {x, z} := by ext i; simp [q]; grind
  have l' : q \ A = {r, y} := by ext i; simp [q]; grind
  have t : B ∩ q = {y, z} := by ext i; simp [q]; grind
  have t' : q \ B = {r, x} := by ext i; simp [q]; grind
  simp [Witnesses, restrictSplit, l, l', t, t', rx, ry, xz, yz]
  intro e
  have m : ({x,z} : Finset α) ∈ ({({x,z} : Finset α), {r,y}} : Resolution α) := by simp
  rw [e] at m
  simp only [mem_insert, mem_singleton] at m
  rcases m with m | m
  · have h : x ∈ ({x,z} : Finset α) := by simp
    rw [m] at h
    exact (show x ∉ ({y,z} : Finset α) by simp [xy, xz]) h
  · have h : z ∈ ({x,z} : Finset α) := by simp
    rw [m] at h
    exact (show z ∉ ({r,x} : Finset α) by simp [Ne.symm rz, Ne.symm xz]) h

end SparseQuest
