module
public import Decoding.Columns

@[expose] public noncomputable section

namespace Decoding
namespace Tie

private def R : Rows (Fin 2) 2 := ⟨id, fun _ => 0, fun _ _ h _ => h⟩
private def paired : Alignment (Fin 2) := [{0,1}]
private def splitAt (x y : Fin 2) : Alignment (Fin 2) := [{x}, {y}]
private def bank : List (Alignment (Fin 2)) := [paired, splitAt 0 1]

private lemma pairedValid : WellFormed R paired := by
  refine ⟨by decide, by decide, ?_⟩
  intro pre mid post a b h
  have hl := congrArg List.length h
  simp only [paired, List.length_cons, List.length_append, List.length_nil] at hl
  omega

private lemma splitValid (x y : Fin 2) (hxy : x ≠ y) : WellFormed R (splitAt x y) := by
  refine ⟨?_, ?_, ?_⟩
  · revert hxy
    revert x y
    decide
  · simp [splitAt,R]
  intro pre mid post a b h
  have hl := congrArg List.length h
  simp only [splitAt, List.length_cons, List.length_append, List.length_nil] at hl
  have e : pre = [] := List.length_eq_zero_iff.mp (by omega)
  have f : mid = [] := List.length_eq_zero_iff.mp (by omega)
  simp [splitAt, e, f] at h
  rcases h with ⟨rfl, rfl, _⟩
  simp [R,hxy]

private lemma unavailable : ¬ SupportedPath R bank (splitAt 1 0) := by
  intro h
  obtain ⟨s,hs,pre,post,e,p⟩ := h.2 [] [{0}] {1} rfl
  have u : {1} ∈ s := by rw [e]; simp
  simp only [bank, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · revert u
    decide
  have v := List.append_eq_cons_iff.mp e.symm
  rcases v with ⟨_,h⟩ | ⟨pre',rfl,_⟩
  · exact (by decide : ({1} : Finset (Fin 2)) ≠ {0}) (List.cons.inj h).1
  · have w := congrFun p 0
    have he : (({0} : Finset (Fin 2)).filter (fun x => R.row x = 0)).card = 1 := by decide
    simp only [«prefix», List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he] at w
    omega

private lemma upper (c : Finset (Fin 2)) : frequency bank c ≤ 1/2 := by
  have h : c ∈ paired → c ∉ splitAt 0 1 := by
    intro hc
    have e : c = {0,1} := List.mem_singleton.mp hc
    subst c
    decide
  unfold frequency bank
  by_cases u : c ∈ paired
  · simp [u, h u]
  · by_cases v : c ∈ splitAt 0 1 <;> norm_num [u,v]

private lemma wins : IsDecoder R bank paired := by
  refine ⟨⟨pairedValid, ?_⟩, ?_⟩
  · intro pre post c e
    exact ⟨paired, by simp [bank], pre, post, e, rfl⟩
  intro A h
  rw [scoreAt h.1, scoreAt pairedValid]
  apply Finset.sum_le_sum
  intro x _
  have e : frequency bank (columnAt paired x) = 1/2 := by
    have he : columnAt paired x = {0,1} := by revert x; decide
    rw [he]
    have h1 : ({0,1} : Finset (Fin 2)) ∉ splitAt 0 1 := by decide
    simp [frequency, bank, h1, paired]
  rw [e]
  exact upper _

end Tie

open Tie in
theorem missingSharp :
    ∃ (rows : Rows (Fin 2) 2) (samples : List (Alignment (Fin 2))) (A B : Alignment (Fin 2)),
      samples ≠ [] ∧ (∀ s ∈ samples, WellFormed rows s) ∧ WellFormed rows B ∧
      ¬ SupportedPath rows samples B ∧ IsDecoder rows samples A ∧
      mismatch A B = 2 ∧ risk samples B = 1 := by
  refine ⟨R,bank,paired,splitAt 1 0,by decide,?_,splitValid 1 0 (by decide),
    unavailable,wins,by decide,?_⟩
  · simpa [bank] using And.intro pairedValid (splitValid 0 1 (by decide))
  · have h : mismatch paired (splitAt 1 0) = 2 := by decide
    have g : mismatch (splitAt 0 1) (splitAt 1 0) = 0 := by decide
    norm_num [risk, bank, h, g]

end Decoding
