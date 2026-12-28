module
public import AlignmentMargins.Caterpillar
public import AlignmentMargins.Innovation

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

namespace Spine

variable {n : ℕ} {hn : 4 ≤ n} {π : Equiv.Perm (Fin n)} {t : ℝ} {ht : 0 < t}
  {ht' : t ≤ 1/2}

local notation "T" => tree hn π t ht ht'

lemma trace_spine {v u : Fin (n-2+n)} (hv : v.val < n-2) :
    Relation.ReflTransGen (fun x y => par hn y = some x) u v ↔ u.val ≤ v.val := by
  constructor
  · intro hp
    induction hp with
    | refl => exact le_rfl
    | @tail a b _ h ih =>
      rw [par_eq] at h
      split at h <;> exact (ih (by omega)).trans (by omega)
  intro h
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases h' : u = v
    · rw [h']
    let p : Fin (n-2+n) := ⟨v.val-1,by omega⟩
    have hp : par hn v = some p := (par_eq hn v p).mpr
      ⟨by omega,by rw [ite_eq_left hv]⟩
    exact (ih p (by simp only [p,Fin.lt_def]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega)).tail hp

lemma below_spine (i : Fin n) (v : Fin (n-2+n)) :
    i ∈ splitSide T v ↔ v = tip π i ∨ v.val < n-2 ∧ (v.val = 0 ∨ v.val < (π i).val) := by
  simp only [splitSide,mem_filter,mem_univ,true_and,below]
  change Relation.ReflTransGen (fun x y => par hn y = some x) v (tip π i) ↔ _
  let p : Fin (n-2+n) := ⟨min ((π i).val-1) (n-3),by omega⟩
  have hp : par hn (tip π i) = some p := by
    rw [par_eq]
    rw [ite_eq_right (show ¬(tip π i).val < n-2 by simp [tip])]
    simp only [tip,Function.Embedding.coeFn_mk,p]
    omega
  have small : p.val < n-2 := by dsimp [p]; omega
  constructor
  · intro h
    rcases h.cases_tail with he | ⟨x,hx,hxy⟩
    · exact .inl he.symm
    obtain rfl := Option.some.inj (hxy.symm.trans hp)
    have hh := (trace_spine (hn := hn) small).mp hx
    dsimp [p] at hh
    right
    omega
  rintro (rfl|h)
  · exact .refl
  exact ((trace_spine (hn := hn) small).mpr (by dsimp [p]; omega)).tail hp

lemma split_internal {A : Finset (Fin n)} (h : internalSplit T A) :
    ∃ v : Fin (n-2+n), 0 < v.val ∧ v.val < n-2 ∧
      (A = splitSide T v ∨ A = univ \ splitSide T v) := by
  obtain ⟨ha,hb,v,hv,he⟩ := h
  change Fin (n-2+n) at v
  have hv0 : v.val ≠ 0 := fun e => hv (Fin.ext e)
  refine ⟨v,by omega,?_,he⟩
  by_contra! hv'
  obtain ⟨i,hi⟩ := (tip_iff π v).mpr hv'
  have hsub : splitSide T v = {i} := by
    ext j
    rw [below_spine,mem_singleton]
    simp only [not_lt.mpr hv',false_and,or_false]
    simp [← hi,eq_comm]
  rw [hsub] at he
  rcases he with rfl|rfl
  · simp at ha
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton] at hb
    omega

end Spine
end AlignmentMarginsProof
