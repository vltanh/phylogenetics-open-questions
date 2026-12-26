module
public import AlignmentMargins.Defs

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

namespace Spine

def par {n : ℕ} (hn : 4 ≤ n) (v : Fin (n-2+n)) : Option (Fin (n-2+n)) :=
  if v.val = 0 then none else
    some ⟨if v.val < n-2 then v.val-1 else min (v.val-(n-2)-1) (n-3), by split <;> omega⟩

def tip {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n ↪ Fin (n-2+n) where
  toFun i := ⟨n-2+(π i).val,by omega⟩
  inj' := by
    intro i j h
    apply π.injective
    simp at h
    exact Fin.ext h

lemma tip_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n-2+n)) :
    (∃ i, tip π i = v) ↔ n-2 ≤ v.val := by
  constructor
  · rintro ⟨i,rfl⟩
    exact Nat.le_add_right _ _
  intro h
  let i : Fin n := ⟨v.val-(n-2),by omega⟩
  refine ⟨π.symm i,?_⟩
  apply Fin.ext
  change n-2+(π (π.symm i)).val = v.val
  rw [π.apply_symm_apply]
  dsimp [i]
  omega

lemma par_eq {n : ℕ} (hn : 4 ≤ n) (v u : Fin (n-2+n)) : par hn v = some u ↔
    0 < v.val ∧ (if v.val < n-2 then v.val-1 else min (v.val-(n-2)-1) (n-3)) = u.val := by
  unfold par
  split
  · simp_all
  · simp only [Option.some.injEq,Fin.ext_iff]
    split <;> omega

lemma par_children {n : ℕ} (hn : 4 ≤ n) (v : Fin (n-2+n)) (h : v.val < n-2) :
    (univ.filter fun c => par hn c = some v).card = if v.val = 0 then 3 else 2 := by
  let x : Fin (n-2+n) := ⟨n-2+v.val+1, by omega⟩
  let y : Fin (n-2+n) := ⟨if v.val = n-3 then n-2+n-1 else v.val+1, by split <;> omega⟩
  let z : Fin (n-2+n) := ⟨n-2, by omega⟩
  have hxy : x ≠ y := by simp only [x,y,ne_eq,Fin.ext_iff]; split <;> omega
  by_cases hv : v.val = 0
  · have he : (univ.filter fun c => par hn c = some v) = {z,x,y} := by
      ext u
      simp only [par_eq,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,x,y,z,Fin.ext_iff]
      split_ifs <;> omega
    have hzx : z ≠ x := by simp only [x,z,ne_eq,Fin.ext_iff]; omega
    have hzy : z ≠ y := by simp only [z,y,ne_eq,Fin.ext_iff]; split <;> omega
    rw [he]
    simp [hv,hxy,hzx,hzy]
  · have he : (univ.filter fun c => par hn c = some v) = {x,y} := by
      ext u
      simp only [par_eq,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,x,y,Fin.ext_iff]
      split_ifs <;> omega
    rw [he]
    simp [hv,hxy]

noncomputable abbrev tree {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin n)) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1/2) : Model n where
  k := n-2+n
  root := ⟨0,by omega⟩
  parent := par hn
  uniqueRoot := by
    intro v
    unfold par
    simp [Fin.ext_iff]
  ordered := by
    intro v u h
    rw [par_eq] at h
    split at h <;> omega
  tip := tip π
  leaves := by
    intro v
    rw [tip_iff]
    constructor
    · rintro hv ⟨c,hc⟩
      rw [par_eq] at hc
      split at hc <;> omega
    intro h
    by_contra! hv
    have he := par_children hn v hv
    have hz : (univ.filter fun c => par hn c = some v) = ∅ := by
      ext c
      simp [(show par hn c ≠ some v from fun hc => h ⟨c,hc⟩)]
    rw [hz,card_empty] at he
    split at he <;> omega
  binary := by
    intro v hv
    rw [tip_iff] at hv
    simpa only [Fin.ext_iff] using par_children hn v (not_le.mp hv)
  theta v := if v.val = n-2 then t else if v.val = n-2+n-1 then 1/4 else 1/2
  positive := by intro v; split_ifs <;> linarith
  belowOne := by intro v; split_ifs <;> linarith

end Spine
end AlignmentMarginsProof
