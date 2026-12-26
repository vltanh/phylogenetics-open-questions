module
public import AlignmentMargins.Spine

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

namespace Spine

def flip (n : ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then 0 else n-i.val,by split <;> omega⟩

lemma flip_flip (n : ℕ) : Function.Involutive (flip n) := by
  intro i
  simp only [flip,Fin.ext_iff]
  split_ifs <;> omega

def rev (n : ℕ) : Equiv.Perm (Fin n) := (flip_flip n).toPerm


variable {n : ℕ} {hn : 4 ≤ n} {π : Equiv.Perm (Fin n)} {t : ℝ} {ht : 0 < t}
  {ht' : t ≤ 1/2}

local notation "T" => tree hn π t ht ht'

lemma rev_value (i : Fin n) : (rev n i).val = if i.val = 0 then 0 else n-i.val := rfl

lemma cat_split {A : Finset (Fin n)} (h : internalSplit T A)
    (z i : Fin n) (hz : (π z).val = 0) (hi : (π i).val = 1 ∨ (π i).val = n-1) :
    ((z ∈ A) ↔ (i ∈ A)) ↔ (π i).val = 1 := by
  obtain ⟨v,hv,hv',hA⟩ := split_internal h
  have hmem (j : Fin n) : j ∈ splitSide T v ↔ v.val < (π j).val := by
    have hne : v ≠ tip π j := by
      intro h'
      exact not_le.mpr hv' ((tip_iff π v).mp ⟨j,h'.symm⟩)
    simp [below_spine,hne,hv',hv.ne']
  rcases hA with e | e
  · rw [e,hmem,hmem,hz]
    omega
  erw [e,Finset.mem_sdiff,Finset.mem_sdiff,hmem,hmem,hz]
  simp only [mem_univ,true_and]
  omega

lemma disjoint_splits (A : Finset (Fin n))
    (ha : internalSplit (tree hn (Equiv.refl _) t ht ht') A) :
    ¬internalSplit (tree hn (rev n) t ht ht') A := by
  intro hb
  let z : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  have hh := (cat_split ha z i rfl (.inl rfl)).mpr rfl
  have hz : (rev n z).val = 0 := by simp [rev_value,z]
  have hi : (rev n i).val = n-1 := by simp [rev_value,i]
  have he := (cat_split hb z i hz (.inr hi)).mp hh
  omega

lemma half (v : Fin (n-2+n)) : (T).theta v ≤ 1/2 := by
  dsimp only
  split_ifs <;> linarith

lemma focal_small (z i : Fin n) (hz : (π z).val = 0) (hi : i ≠ z) :
    0 < corr T z i ∧ corr T z i ≤ t := by
  classical
  let r := fun v : Fin (n-2+n) =>
    if (z ∈ splitSide T v) ≠ (i ∈ splitSide T v) then (T).theta v else 1
  have hp (v) : 0 < r v := by
    unfold r
    split
    · exact (T).positive v
    · exact one_pos
  have hle (v) : r v ≤ 1 := by
    unfold r
    split
    · exact ((T).belowOne v).le
    · exact le_rfl
  change 0 < ∏ v, r v ∧ (∏ v, r v) ≤ t
  refine ⟨prod_pos (fun v _ => hp v),?_⟩
  have hr : r (tip π z) = t := by
    have hs : ¬ (tip π z).val < n-2 := not_lt.mpr ((tip_iff π _).mp ⟨z,rfl⟩)
    have hc : z ∈ splitSide T (tip π z) := (below_spine z _).mpr (.inl rfl)
    have hd : i ∉ splitSide T (tip π z) := by simp [below_spine,hs,hi.symm]
    simp [r,hc,hd]
    simp [tip,hz]
  rw [← mul_prod_erase _ _ (mem_univ (tip π z)),hr]
  exact mul_le_of_le_one_right ht.le (prod_le_one₀ (fun v _ => (hp v).le) (fun v _ => hle v))

end Spine
end AlignmentMarginsProof
