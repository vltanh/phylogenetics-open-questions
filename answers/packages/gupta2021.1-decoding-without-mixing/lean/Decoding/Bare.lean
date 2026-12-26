module
public import Decoding.Columns

@[expose] public noncomputable section
namespace Decoding
namespace Bare

private abbrev Al := Alignment (Fin 6)
private def R : Rows (Fin 6) 6 := ⟨id, fun _ => 0, fun _ _ h _ => h⟩
private def A : Al := [{0},{1},{2},{3},{4},{5}]
private def B : Al := [{0,1},{2,3},{4,5}]
private def samples : List Al :=
  [A, [{0},{2,3},{4,5},{1}], [{2},{0,1},{4,5},{3}], [{4},{0,1},{2,3},{5}]]

private lemma valid {T : Al}
    (e : ∀ r : Fin 6, (T.filter fun c => decide (r ∈ c)).length = 1)
    (h : ∀ c ∈ T, c.Nonempty) : WellFormed R T := by
  refine ⟨e,fun c hc => ⟨h c hc,fun _ _ _ _ he => he⟩,?_⟩
  intro pre mid post a b he x hx y hy hxy
  have q : x = y := hxy
  subst y
  have g := e x
  rw [he] at g
  simp [hx,hy] at g
  omega

private lemma good (s : Al) (hs : s ∈ samples) : WellFormed R s := by
  have e : ∀ t ∈ samples, ∀ r : Fin 6,
      (t.filter fun c => decide (r ∈ c)).length = 1 := by
    simp only [samples,List.forall_mem_cons]
    decide
  have h : ∀ t ∈ samples, ∀ c ∈ t, c.Nonempty := by
    simp only [samples,List.forall_mem_cons]
    decide
  exact valid (e s hs) (h s hs)

private lemma goodB : WellFormed R B := by
  apply valid
  · decide
  · simp [B]

private lemma upper (c : Finset (Fin 6)) : frequency samples c ≤ 1/2 := by
  have e : ∀ a : Finset (Fin 6),
      (samples.filter fun s => decide (a ∈ s)).length ≤ 2 := by decide +kernel
  unfold frequency
  rw [show samples.length = 4 by rfl]
  have h : ((samples.filter fun s => decide (c ∈ s)).length : ℝ) ≤ 2 := by exact_mod_cast e c
  norm_num
  linarith

private lemma wins : IsDecoder R samples A := by
  have ha : A ∈ samples := by decide
  refine ⟨⟨good A ha, ?_⟩,?_⟩
  · intro pre post c e
    exact ⟨A,ha,pre,post,e,rfl⟩
  intro T ht
  rw [scoreAt ht.1, scoreAt (good A ha)]
  apply Finset.sum_le_sum
  intro x _
  have e : ∀ r, (samples.filter fun s => decide (columnAt A r ∈ s)).length = 2 := by decide
  have eq : frequency samples (columnAt A x) = 1/2 := by
    rw [frequency, e, show samples.length = 4 by rfl]
    norm_num
  rw [eq]
  exact upper _

private lemma missing (T : Al) (ht : SupportedPath R samples T) :
    0 < mismatch T B := by
  cases T with
  | nil => have e := ht.1.1 0; simp at e
  | cons c t =>
    obtain ⟨s,hs,pre,post,h,p⟩ := ht.2 [] t c rfl
    have en : pre = [] := by
      cases pre with
      | nil => rfl
      | cons a l =>
        have ha : a ∈ s := by rw [h]; simp
        obtain ⟨x,hx⟩ := ((good s hs).2.1 a ha).1
        have w := congrFun p x
        have pos : 0 < (a.filter fun y => R.row y = x).card :=
          Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
        simp only [«prefix»,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons] at w
        omega
    subst pre
    have first : ∀ t ∈ samples, (t.head?.getD ∅).card = 1 := by
      simp only [samples,List.forall_mem_cons]
      decide
    have he := first s hs
    rw [h] at he
    change c.card = 1 at he
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < c.card by omega)
    apply Finset.card_pos.mpr
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have size : ∀ x, (columnAt B x).card = 2 := by decide
    rw [atOfMem ht.1 List.mem_cons_self hx]
    intro e
    rw [e,size] at he
    contradiction

end Bare

open Bare in
theorem bareSharp :
    ∃ (rows : Rows (Fin 6) 6) (bank : List (Alignment (Fin 6))) (a b : Alignment (Fin 6)),
      bank ≠ [] ∧ (∀ s ∈ bank, WellFormed rows s) ∧ WellFormed rows b ∧
      (∀ t, SupportedPath rows bank t → 0 < mismatch t b) ∧ IsDecoder rows bank a ∧
      mismatch a b = 6 ∧ risk bank b = 3 := by
  refine ⟨R, samples, A, B, by decide, good, goodB, missing, wins, by decide, ?_⟩
  have e : (samples.map fun t => mismatch t B) = [6,2,2,2] := by decide
  have f := congrArg (List.map (fun n : ℕ => (n : ℝ))) e
  rw [List.map_map] at f
  unfold risk
  change ((samples.map ((fun n : ℕ => (n : ℝ)) ∘ fun t => mismatch t B)).sum / samples.length) = _
  rw [f, show samples.length = 4 by rfl]
  norm_num

end Decoding
