import OneSided.Defs

namespace OneSided
open Vertex

set_option maxHeartbeats 0 in
theorem sound {n m : ℕ} (hn : 2 ≤ n) (C : Clauses n m)
    (hc : Separated C) (hfit : Fits C 402) : Satisfiable C := by
  classical
  rcases hfit with ⟨d, T, hf⟩
  have A (i : Fin n) : 2000 ≤ d (lit (i, false)) (lit (i, true)) := by
    have h := (hf (lit (i, false)) (lit (i, true))).1
    norm_num [data, base] at h
    linarith
  have H (i : Fin n) (b : Bool) : d (hub i) (lit (i, b)) ≤ 1003 := by
    have h := (hf (hub i) (lit (i, b))).2
    norm_num [data, base] at h
    exact h
  have V (i : Fin n) (b : Bool) : d center (lit (i, b)) ≤ 1103 := by
    have h := (hf center (lit (i, b))).2
    norm_num [data, base] at h
    exact h
  have HH (i j : Fin n) (hij : i ≠ j) : 200 ≤ d (hub i) (hub j) := by
    have h := (hf (hub i) (hub j)).1
    simp [data, base, hij] at h
    linarith
  have CL (j : Fin m) (k : Fin 3) (l : Lit n) (h : Involved C j k l) :
      d (clause j k) (lit l) ≤ 1103 := by
    have he := (hf (clause j k) (lit l)).2
    norm_num [data, base, h] at he
    exact he
  have CC (j : Fin m) (k t : Fin 3) (hkt : k ≠ t) :
      200 ≤ d (clause j k) (clause j t) := by
    have h := (hf (clause j k) (clause j t)).1
    simp [data, base, hkt] at h
    linarith
  have vu (i : Fin n) : d center (hub i) ≤ 106 := by
    rcases T.four center (hub i) (lit (i, false)) (lit (i, true)) with h | h
    all_goals linarith [A i, H i false, H i true, V i false, V i true]
  have other (i : Fin n) : ∃ j : Fin n, i ≠ j := by
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have hzo : z ≠ o := by
      intro he
      have hval := congrArg Fin.val he
      norm_num [z, o] at hval
    by_cases he : i = z
    · refine ⟨o, ?_⟩
      simpa [he] using hzo
    · exact ⟨z, he⟩
  have vl (i : Fin n) : 94 ≤ d center (hub i) := by
    obtain ⟨j, hij⟩ := other i
    linarith [HH i j hij, vu j, T.tri (hub i) center (hub j),
      T.symm (hub i) center]
  have far (i : Fin n) : ∃ b : Bool, 1091 ≤ d center (lit (i, b)) := by
    rcases T.four center (hub i) (lit (i, false)) (lit (i, true)) with h | h
    · exact ⟨false, by linarith [vl i, A i, H i true]⟩
    · exact ⟨true, by linarith [vl i, A i, H i false]⟩
  choose f hf' using far
  let F : Fin n → Vertex n m := fun i => lit (i, f i)
  have cross (i j : Fin n) (hij : i ≠ j) : 1185 ≤ d (F i) (hub j) := by
    have hlo : 1091 ≤ d center (F i) := hf' i
    have hhi : d (hub i) (F i) ≤ 1003 := H i (f i)
    rcases T.four (F i) center (hub i) (hub j) with h | h
    · exfalso
      linarith [hlo, hhi, HH i j hij, vu j, T.symm (F i) center,
        T.symm (F i) (hub i)]
    · linarith [hlo, HH i j hij, vu i, T.symm (F i) center]
  have sep (i j : Fin n) (hij : i ≠ j) :
      2158 ≤ d (F i) (F j) ∧ d (F i) (F j) ≤ 2206 := by
    have hhi : d (hub i) (F i) ≤ 1003 := H i (f i)
    have hhj : d (hub j) (F j) ≤ 1003 := H j (f j)
    have hvi : d center (F i) ≤ 1103 := V i (f i)
    have hvj : d center (F j) ≤ 1103 := V j (f j)
    constructor
    · rcases T.four (F i) (hub j) (F j) (hub i) with h | h
      · linarith [cross i j hij, cross j i hij.symm, vu i, vu j,
          T.tri (hub j) center (hub i), T.symm (hub j) center]
      · exfalso
        linarith [cross i j hij, cross j i hij.symm, hhi, hhj,
          T.symm (F i) (hub i)]
    · linarith [hvi, hvj, T.tri (F i) center (F j), T.symm (F i) center]
  refine ⟨fun i => !(f i), ?_⟩
  intro j
  by_contra! hnone
  have hpair (k : Fin 3) : C j k = ((C j k).1, f (C j k).1) := by
    refine Prod.ext rfl ?_
    have h := hnone k
    cases hb : (C j k).2 <;> cases hf : f (C j k).1 <;> simp_all
  let P : Fin 3 → Vertex n m := fun k => lit (C j k)
  have sepP (k t : Fin 3) (hkt : k ≠ t) :
      2158 ≤ d (P k) (P t) ∧ d (P k) (P t) ≤ 2206 := by
    have hv : (C j k).1 ≠ (C j t).1 := fun h => hkt (hc j h)
    have hs := sep (C j k).1 (C j t).1 hv
    change 2158 ≤ d (lit ((C j k).1, f (C j k).1))
      (lit ((C j t).1, f (C j t).1)) ∧
      d (lit ((C j k).1, f (C j k).1))
      (lit ((C j t).1, f (C j t).1)) ≤ 2206 at hs
    rw [← hpair k, ← hpair t] at hs
    exact hs
  have close (k t : Fin 3) (hkt : t ≠ k) :
      d (clause j k) (P t) ≤ 1103 := CL j k (C j t) ⟨t, hkt, rfl⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h00 : d (clause j 0) (P 0) ≤ 1151 := by
    rcases T.four (clause j 0) (P 0) (P 1) (P 2) with h | h
    all_goals linarith [(sepP 1 2 h12).1, (sepP 0 1 h01).2,
      (sepP 0 2 h02).2, close 0 1 h01.symm, close 0 2 h02.symm]
  have h11 : d (clause j 1) (P 1) ≤ 1151 := by
    rcases T.four (clause j 1) (P 1) (P 0) (P 2) with h | h
    all_goals linarith [(sepP 0 2 h02).1, (sepP 1 0 h01.symm).2,
      (sepP 1 2 h12).2, close 1 0 h01, close 1 2 h12.symm]
  rcases T.four (clause j 0) (clause j 1) (P 0) (P 1) with h | h
  all_goals linarith [CC j 0 1 h01, (sepP 0 1 h01).1,
    h00, h11, close 0 1 h01.symm, close 1 0 h01]

end OneSided
