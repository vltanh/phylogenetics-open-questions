module
public import StarRefinement.Defs
@[expose] public noncomputable section
namespace StarRefinement

theorem word_append (A B : Aln α k) (i : Fin k) : word (A++B) i = word A i++word B i := by
  simp [word]

theorem word_snoc (A : Aln α k) (q : Col α k) (i : Fin k) :
    word (A++[q]) i = word A i++(q i).toList := by
  cases eq : q i <;> simp [word,eq]

theorem prefix_peel (v L : List α) (q : Option α) (x : ℕ) (bound : x ≤ v.length)
    (eq : L++q.toList = v.take x) :
    L = v.take (if q.isSome then x-1 else x) ∧
    q = (if q.isSome then v[x-1]? else none) ∧ (q.isSome → 0 < x) := by
  cases q with
  | none => simpa using eq
  | some a =>
    have len := congrArg List.length eq
    simp only [Option.toList_some,List.length_append,List.length_singleton,
      List.length_take,Nat.min_eq_left bound] at len
    have positive : 0 < x := by omega
    have valid : x-1 < v.length := by omega
    have split : v.take x = v.take (x-1)++[v[x-1]] := by
      simpa only [show x-1+1=x by omega] using List.take_succ_eq_append_getElem valid
    have parts := List.append_inj' (eq.trans split) (show [a].length = [v[x-1]].length by rfl)
    simp only [Option.isSome_some,ite_true]
    refine ⟨parts.1,?_,fun _ => positive⟩
    rw [List.getElem?_eq_getElem valid]
    exact congrArg some (List.singleton_inj.mp parts.2)

/-- Manuscript theorem `dp`, in the original concrete alignment model. -/
theorem last_column_core (d : Price α) (b : Fin h → Nat) (v : Fin h → List α)
    (x : Fin h → Nat) (bounded : ∀ i, x i ≤ (v i).length) (live : ∃ i, 0 < x i) (z : ℝ) :
    (∃ A, aligns A (prefixWords v x) ∧ cost d b A = z) ↔
    ∃ J : Finset (Fin h), J.Nonempty ∧ (∀ i ∈ J, 0 < x i) ∧
      ∃ B, aligns B (prefixWords v (previous x J)) ∧
        cost d b B + priceColumn d b (lastCol v x J) = z := by
  classical
  constructor
  · rintro ⟨A,legal,score⟩
    have nonempty : A ≠ [] := by
      intro empty
      obtain ⟨i,pos⟩ := live
      have eq := congrArg List.length (legal.2 i)
      simp only [empty,word,List.filterMap_nil,List.length_nil,prefixWords,List.length_take,
        Nat.min_eq_left (bounded i)] at eq
      omega
    obtain ⟨B,q,rfl⟩ := (List.eq_nil_or_concat' A).resolve_left nonempty
    let J : Finset (Fin h) := Finset.univ.filter (fun i => (q i).isSome)
    have jm : ∀ i, i ∈ J ↔ (q i).isSome := by intro i; simp [J]
    have peel (i : Fin h) := prefix_peel (v i) (word B i) (q i) (x i) (bounded i)
      ((word_snoc B q i).symm.trans (legal.2 i))
    have ne : J.Nonempty := by
      obtain ⟨i,hi⟩ := legal.1 q (by simp)
      exact ⟨i,(jm i).mpr hi⟩
    refine ⟨J,ne,fun i hi => (peel i).2.2 ((jm i).mp hi),B,⟨?_,?_⟩,?_⟩
    · intro r hr
      exact legal.1 r (List.mem_append_left _ hr)
    · intro i
      simpa only [prefixWords,previous,← jm i] using (peel i).1
    · have same : q = lastCol v x J := by
        funext i
        simpa only [lastCol,← jm i] using (peel i).2.1
      simpa only [cost,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,same] using score
  · rintro ⟨J,ne,positive,B,legal,score⟩
    let q := lastCol v x J
    have qsome (i : Fin h) (hi : i ∈ J) : (q i).isSome := by
      have bound : x i-1 < (v i).length := by have := positive i hi; have := bounded i; omega
      simp only [q,lastCol,if_pos hi,List.getElem?_eq_getElem bound,Option.isSome_some]
    refine ⟨B++[q],⟨?_,?_⟩,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr|hr
      · exact legal.1 r hr
      · have eq : r = q := List.mem_singleton.mp hr
        subst r
        obtain ⟨i,hi⟩ := ne
        exact ⟨i,qsome i hi⟩
    · intro i
      rw [word_snoc,legal.2 i]
      dsimp only [prefixWords,previous,q,lastCol]
      by_cases hi : i ∈ J
      · simp only [if_pos hi]
        simpa only [show x i-1+1=x i by have := positive i hi; omega] using
          (List.take_add_one (l := v i) (i := x i-1)).symm
      · simp only [if_neg hi,Option.toList_none,List.append_nil]
    · simpa only [cost,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] using score

end StarRefinement
