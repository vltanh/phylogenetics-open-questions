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

private lemma four_regions {α : Type*} [DecidableEq α] (V : Finset α)
    (r x y z : α) (A B : Split α) (inV : r ∈ V) (subA : A ⊆ V) (subB : B ⊆ V)
    (ar : r ∉ A) (br : r ∉ B) (ax : x ∈ A) (bx : x ∉ B)
    (by' : y ∈ B) (ay : y ∉ A) (az : z ∈ A) (bz : z ∈ B) :
    let q := ({r,x,y,z} : Finset α)
    q ⊆ V ∧ q.card = 4 ∧ Witnesses q A B := by
  intro q
  have rx : r ≠ x := by grind
  have ry : r ≠ y := by grind
  have rz : r ≠ z := by grind
  have xy : x ≠ y := by grind
  have xz : x ≠ z := by grind
  have yz : y ≠ z := by grind
  refine ⟨?_, ?_, ?_⟩
  · simp [q, insert_subset_iff, inV, subA ax, subB by', subA az]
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
  obtain ⟨sub,size,w⟩ := four_regions V r x y z A B inV validA.1 validB.1 ar br
    ax bx by' ay az bz
  exact ⟨_,sub,size,by simp,w⟩

/-- A fixed transversal and all its single-region substitutions supply n-3 probes. -/
theorem manyWitnesses {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (A B : Split α) (inV : r ∈ V)
    (validA : ValidSplit V r A) (validB : ValidSplit V r B)
    (cross : Conflict A B) :
    V.card - 3 ≤ ((V.powersetCard 4).filter fun q => Witnesses q A B).card := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, z, hz⟩ := cross
  obtain ⟨ax, bx⟩ := mem_sdiff.mp hx
  obtain ⟨by', ay⟩ := mem_sdiff.mp hy
  obtain ⟨az, bz⟩ := mem_inter.mp hz
  have ar := validA.2.1
  have br := validB.2.1
  let F : Finset α := {x,y,z}
  let base : Finset α := insert r F
  have size : F.card = 3 := by
    have xy : x ≠ y := by grind
    have xz : x ≠ z := by grind
    have yz : y ≠ z := by grind
    simp [F,xy,xz,yz]
  have sub : F ⊆ V := by simp [F,insert_subset_iff,validA.1 ax,validB.1 by',validA.1 az]
  have aux (t : α) (ht : t ∈ V) :
      ∃ q : Finset α, q ⊆ V ∧ q.card = 4 ∧ Witnesses q A B ∧ t ∈ q ∧ q ⊆ insert t base := by
    by_cases ha : t ∈ A <;> by_cases hb : t ∈ B
    · obtain ⟨h,u,w⟩ := four_regions V r x y t A B inV validA.1 validB.1 ar br
        ax bx by' ay ha hb
      exact ⟨_,h,u,w,by simp,by simp [insert_subset_iff,base,F]⟩
    · obtain ⟨h,u,w⟩ := four_regions V r t y z A B inV validA.1 validB.1 ar br
        ha hb by' ay az bz
      exact ⟨_,h,u,w,by simp,by simp [insert_subset_iff,base,F]⟩
    · obtain ⟨h,u,w⟩ := four_regions V r x t z A B inV validA.1 validB.1 ar br
        ax bx hb ha az bz
      exact ⟨_,h,u,w,by simp,by simp [insert_subset_iff,base,F]⟩
    · obtain ⟨h,u,w⟩ := four_regions V t x y z A B ht validA.1 validB.1 ha hb
        ax bx by' ay az bz
      exact ⟨_,h,u,w,by simp,by simp [insert_subset_iff,base,F]⟩
  choose! f hs hc hw hm hi using aux
  rw [← size,← card_sdiff_of_subset sub]
  apply card_le_card_of_injOn f
  · intro i hi
    have h := (mem_sdiff.mp hi).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs i h,hc i h⟩,hw i h⟩
  intro i h₁ j h₂ eq
  obtain ⟨iv,ifree⟩ := mem_sdiff.mp h₁
  obtain ⟨jv,jfree⟩ := mem_sdiff.mp h₂
  have h := hi j jv (eq ▸ hm i iv : i ∈ f j)
  have g := hi i iv (eq.symm ▸ hm j jv : j ∈ f i)
  simp only [base,mem_insert] at h g
  grind

end SparseQuest
