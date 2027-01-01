module

public import EditRadius.Length
public import EditRadius.Main

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem no_failures {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (X : Word) :
    (failed T b X).card ≤ 0 ↔ ∀ i, lev X (T i) ≤ b i := by
  simp [failed,Finset.filter_eq_empty_iff]

private theorem all_rows {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (b : I → ℕ) (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (hi : ∀ i, b i ≤ r) :
    searches T b 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ X.length = L ∧ ∀ i, lev X (T i) ≤ b i := by
  rw [center_alphabet T b 0 r A _ hi ht ha _ (by simp)]
  simp only [no_failures]

/-- **Lemma 14** (`lem:cap`). The prescribed length search with insertion budgets decides bounded common supersequence. -/
theorem supersequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, (T i).length ≤ L) (hi : ∀ i, L - (T i).length ≤ r) :
    searches T (fun i => L - (T i).length) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ X.length ≤ L ∧ ∀ i, (T i).Sublist X := by
  rw [all_rows T A i₀ _ L r ha ht hi]
  constructor
  · rintro ⟨X,hx,len,ok⟩
    refine ⟨X,hx,len.le,fun i => (length_tight (T i) X).mp ?_⟩
    rw [lev_symm]
    have := ok i
    have := lo i
    have := lev_band X (T i)
    omega
  rintro ⟨X,hx,len,ok⟩
  obtain ⟨c,hc⟩ := ha
  let Y := X ++ List.replicate (L-X.length) c
  have eq : Y.length = L := by simp [Y]; omega
  refine ⟨Y,?_,eq,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with mem | mem
    · exact hx a mem
    exact (List.mem_replicate.mp mem).2.symm ▸ hc
  intro i
  rw [lev_symm]
  have d := (length_tight (T i) Y).mpr ((ok i).trans (List.sublist_append_left ..))
  omega

/-- **Lemma 14** (`lem:cap`). The prescribed length search with deletion budgets decides common subsequence above a threshold. -/
theorem subsequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, L ≤ (T i).length) (hi : ∀ i, (T i).length - L ≤ r) :
    searches T (fun i => (T i).length - L) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ L ≤ X.length ∧ ∀ i, X.Sublist (T i) := by
  rw [all_rows T A i₀ _ L r ha ht hi]
  constructor
  · rintro ⟨X,hx,len,ok⟩
    refine ⟨X,hx,len.ge,fun i => (length_tight X (T i)).mp ?_⟩
    have := ok i
    have := lo i
    have := lev_band X (T i)
    omega
  rintro ⟨X,hx,len,ok⟩
  have eq : (X.take L).length = L := by rw [List.length_take, min_eq_left len]
  refine ⟨X.take L,fun a ha => hx a (List.mem_of_mem_take ha),eq,fun i => ?_⟩
  have d := (length_tight (X.take L) (T i)).mpr ((List.take_sublist ..).trans (ok i))
  omega

end EditRadius
