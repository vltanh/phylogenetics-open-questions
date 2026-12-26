module

public import TaxonSplits.Intervals

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

def mass (w : Split n → ℝ) (a b c d : Fin n) : ℝ :=
  ∑ t : Split n, if dividesPair t a b c d then w t else 0

variable {w : Split n → ℝ} {a b c d : Fin n}

lemma path_difference (w : Split n → ℝ) (a b c d : Fin n) :
    paths w a c + paths w b d - paths w a b - paths w c d =
      2 * (mass w a b c d - mass w a c b d) := by
  simp only [paths,mass,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases ha : a ∈ t.val <;> by_cases hb : b ∈ t.val <;>
    by_cases hc : c ∈ t.val <;> by_cases hd : d ∈ t.val <;>
    simp [crossing,splitType,dividesPair,ha,hb,hc,hd] <;> ring

lemma mass_nn (hw : ∀ t, 0 ≤ w t) (a b c d : Fin n) : 0 ≤ mass w a b c d :=
  sum_nonneg fun t _ => by split <;> simp [hw]

lemma at_least (hw : ∀ t, 0 ≤ w t) (hs : dividesPair s a b c d) :
    w s ≤ mass w a b c d := by
  unfold mass
  convert single_le_sum (f := fun t => if dividesPair t a b c d then w t else 0)
    (fun t _ => by split <;> simp [hw]) (mem_univ s) using 1
  simp [hs]

lemma has_pair (h : mass w a b c d ≠ 0) :
    ∃ t, w t ≠ 0 ∧ dividesPair t a b c d := by
  by_contra hh
  apply h
  refine sum_eq_zero fun t _ => ?_
  split
  next he => exact Classical.byContradiction fun hn => hh ⟨t,hn,he⟩
  rfl

lemma cross_zero (h : Circular w) (hs : dividesPair s a b c d) (hw : w s ≠ 0) :
    mass w a c b d = 0 ∨ mass w a d b c = 0 := by
  obtain ⟨p,_,_,hh⟩ := h
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := has_pair he.1
  obtain ⟨r,hr,hr'⟩ := has_pair he.2
  exact no_three (hh s hw) (hh t ht) (hh r hr) hs ht' hr'

lemma exact_witness (h : Circular w) (s : Split n) :
    ∃ a ∈ s.val, ∃ b ∈ s.val, ∃ c ∈ opposite s, ∃ d ∈ opposite s,
      a ≠ b ∧ c ≠ d ∧ mass w a b c d = w s := by
  obtain ⟨p,hinj,hp,ht⟩ := h
  obtain ⟨_,_,hh⟩ := counts s
  obtain ⟨ha',_,_⟩ := counts s
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,huniq⟩ := unique_witness z rfl s (hp z rfl) hinj
  refine ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,?_⟩
  have hdiv : dividesPair s a b c d := .inl ⟨ha,hb,mem_opp.mp hc,mem_opp.mp hd⟩
  unfold mass
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · simp [hdiv]
  intro t _ hne
  split
  next he =>
    by_contra h'
    exact hne (huniq t (ht t h') he)
  rfl

end TaxonSplitsProof
