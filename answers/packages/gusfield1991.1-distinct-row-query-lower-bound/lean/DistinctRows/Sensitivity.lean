module

public import DistinctRows.Staircase

@[expose] public section

namespace DistinctRows

theorem flip_distinct_of_new_row {n m : ℕ} (M : Matrix n m) (q : Cell n m)
    (hM : Distinct M) (hnew : ∀ i, flip M q q.1 ≠ M i) : Distinct (flip M q) := by
  intro i k he
  by_cases hi : i = q.1
  · by_cases hk : k = q.1
    · exact hi.trans hk.symm
    · have hf : flip M q k = M k := by
        funext j; exact flip_row_ne M q.1 k q.2 j hk
      rw [hi, hf] at he
      exact False.elim (hnew k he)
  · by_cases hk : k = q.1
    · have hf : flip M q i = M i := by
        funext j; exact flip_row_ne M q.1 i q.2 j hi
      rw [hk, hf] at he
      exact False.elim (hnew i he.symm)
    · apply hM
      calc
        M i = flip M q i := by
          funext j
          exact (flip_row_ne M q.1 i q.2 j hi).symm
        _ = flip M q k := he
        _ = M k := by
          funext j
          exact flip_row_ne M q.1 k q.2 j hk

theorem candidate_flip_distinct {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (p : Fin (n - 2) × Fin m) :
    Distinct (flip (staircase n m) (candidateCell p)) := by
  apply flip_distinct_of_new_row _ _ (staircase_distinct hm)
  let a := p.1
  let j := p.2
  by_cases h : a.val < threshold n j.val
  · have ham : a.val < m := by have := a.isLt; omega
    let k : Fin m := ⟨a.val, ham⟩
    have hr : candidateRow a j = (⟨a.val, by have := a.isLt; omega⟩ : Fin n) := by
      apply Fin.ext; simp [candidateRow, h]
    have hkj : k.val < j.val := by dsimp [k]; unfold threshold at h; omega
    have htk : threshold n k.val = a.val := by
      dsimp [threshold, k]; have := a.isLt; omega
    have hkne : k ≠ j := by intro he; have := congrArg Fin.val he; omega
    have h1 : flip (staircase n m) (candidateCell p) (candidateCell p).1 k = true := by
      change flip (staircase n m) (candidateRow a j, j) (candidateRow a j) k = true
      rw [flip_col_ne _ _ _ _ _ hkne, hr]
      simp [staircase, htk]
    have h0 : flip (staircase n m) (candidateCell p) (candidateCell p).1 j = false := by
      change flip (staircase n m) (candidateRow a j, j) (candidateRow a j) j = false
      rw [hr]
      simp [flip, staircase, show a.val ≤ threshold n j.val by omega]
    exact staircase_ne_inversion _ k j hkj h1 h0
  · have ht : threshold n j.val = j.val := by
      unfold threshold at h ⊢; have := a.isLt; omega
    have hjm : j.val + 1 < m := by have := a.isLt; omega
    let k : Fin m := ⟨j.val + 1, hjm⟩
    have hr : (candidateRow a j).val = a.val + 2 := by simp [candidateRow, h]
    have hkj : j.val < k.val := by simp [k]
    have hkne : k ≠ j := by intro he; have := congrArg Fin.val he; dsimp [k] at this; omega
    have h1 : flip (staircase n m) (candidateCell p) (candidateCell p).1 j = true := by
      change flip (staircase n m) (candidateRow a j, j) (candidateRow a j) j = true
      simp [flip, staircase, hr, ht, show ¬a.val + 2 ≤ j.val by omega]
    have h0 : flip (staircase n m) (candidateCell p) (candidateCell p).1 k = false := by
      change flip (staircase n m) (candidateRow a j, j) (candidateRow a j) k = false
      rw [flip_col_ne _ _ _ _ _ hkne]
      simp only [staircase, hr, decide_eq_false_iff_not]
      dsimp [threshold, k]; omega
    exact staircase_ne_inversion _ j k hkj h1 h0

theorem removal_not_rooted {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (r : Fin n) (j : Fin m) (hr : r.val < threshold n j.val)
    (ht : 2 ≤ threshold n j.val) :
    ¬ RootedCompatible (flip (staircase n m) (r,j)) := by
  let t := threshold n j.val
  have htj : t ≤ j.val := by dsimp [t, threshold]; omega
  have htn : t ≤ n - 2 := by dsimp [t, threshold]; omega
  let k : Fin m := ⟨t-1, by omega⟩
  let a : Fin n := ⟨if r.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  let b : Fin n := ⟨t, by omega⟩
  have htk : threshold n k.val = t - 1 := by dsimp [threshold, k]; omega
  have hkj : k ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
  have har : a ≠ r := by intro h; have := congrArg Fin.val h; dsimp [a] at this; split_ifs at this <;> omega
  have hbr : b ≠ r := by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
  apply not_rooted_of_three j k a b r
  · rw [flip_row_ne _ _ _ _ _ har]
    simp only [staircase, decide_eq_true_eq]
    dsimp [a]; split_ifs <;> omega
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp only [staircase, htk, decide_eq_true_eq]
    dsimp [a]; split_ifs <;> omega
  · rw [flip_row_ne _ _ _ _ _ hbr]
    simp [staircase, b, t]
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp only [staircase, htk, decide_eq_false_iff_not]
    dsimp [b]; omega
  · simp [flip, staircase, show r.val ≤ threshold n j.val by omega]
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp only [staircase, htk, decide_eq_true_eq]
    omega

theorem addition_not_rooted {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (r : Fin n) (j : Fin m) (hr : threshold n j.val + 2 ≤ r.val) :
    ¬ RootedCompatible (flip (staircase n m) (r,j)) := by
  have ht : threshold n j.val = j.val := by
    unfold threshold at hr ⊢; have := r.isLt; omega
  have hjm : j.val + 1 < m := by have := r.isLt; omega
  let k : Fin m := ⟨j.val + 1, hjm⟩
  let a : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨j.val + 1, by have := r.isLt; omega⟩
  have htk : threshold n k.val = j.val + 1 := by
    dsimp [threshold, k]; have := r.isLt; omega
  have hkj : k ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
  have har : a ≠ r := by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
  have hcr : c ≠ r := by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
  apply not_rooted_of_three j k a r c
  · rw [flip_row_ne _ _ _ _ _ har]
    simp [staircase, a]
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp [staircase, a]
  · simp [flip, staircase, show ¬r.val ≤ threshold n j.val by omega]
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp only [staircase, htk, decide_eq_false_iff_not]
    omega
  · rw [flip_row_ne _ _ _ _ _ hcr]
    simp [staircase, c, ht]
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp [staircase, c, htk]

theorem rooted_sensitive {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    {q : Cell n m} (hq : q ∈ rootedCells n m) :
    Distinct (flip (staircase n m) q) ∧ ¬RootedCompatible (flip (staircase n m) q) := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  refine ⟨candidate_flip_distinct hn hm p, ?_⟩
  simp only [rootedParameters, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  by_cases h : p.1.val < threshold n p.2.val
  · have hr : (candidateRow p.1 p.2).val = p.1.val := by simp [candidateRow, h]
    apply removal_not_rooted hn hm (candidateRow p.1 p.2) p.2
    · simpa [hr] using h
    · unfold threshold at *; omega
  · have hr : (candidateRow p.1 p.2).val = p.1.val + 2 := by simp [candidateRow, h]
    apply addition_not_rooted hn hm (candidateRow p.1 p.2) p.2
    omega

theorem rooted_of_unrooted_zero {n m : ℕ} {M : Matrix n m}
    (hU : UnrootedCompatible M) (d : Fin n) (hd : ∀ j, M d j = false) :
    RootedCompatible M := by
  intro j k
  by_contra h
  push_neg at h
  obtain ⟨⟨b,hb,hbk⟩,⟨c,hc,hcj⟩,a,ha,hak⟩ := h
  have hbk' : M b k = false := by cases hh : M b k <;> simp_all
  have hcj' : M c j = false := by cases hh : M c j <;> simp_all
  exact hU j k ⟨a,b,c,d,ha,hak,hb,hbk',hcj',hc,hd j,hd k⟩

theorem removal_not_unrooted {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (r : Fin n) (j : Fin m) (hr : r.val < threshold n j.val)
    (ht : 2 ≤ threshold n j.val) :
    ¬ UnrootedCompatible (flip (staircase n m) (r,j)) := by
  intro hU
  apply removal_not_rooted hn hm r j hr ht
  let d : Fin n := ⟨n-1, by omega⟩
  apply rooted_of_unrooted_zero hU d
  intro k
  have hdr : d ≠ r := by
    intro h; have := congrArg Fin.val h
    dsimp [d] at this
    unfold threshold at hr
    omega
  rw [flip_row_ne _ _ _ _ _ hdr]
  simp only [staircase, decide_eq_false_iff_not]
  dsimp [d, threshold]; omega

theorem addition_not_unrooted {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (r : Fin n) (j : Fin m) (hr : threshold n j.val + 2 ≤ r.val)
    (hex : ¬(r.val = n-1 ∧ j.val = n-3)) :
    ¬ UnrootedCompatible (flip (staircase n m) (r,j)) := by
  have ht : threshold n j.val = j.val := by
    unfold threshold at hr ⊢; have := r.isLt; omega
  have hjm : j.val + 1 < m := by have := r.isLt; omega
  let k : Fin m := ⟨j.val + 1, hjm⟩
  let a : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨j.val + 1, by have := r.isLt; omega⟩
  let d : Fin n := ⟨if r.val = n-1 then n-2 else n-1, by split_ifs <;> omega⟩
  have htk : threshold n k.val = j.val + 1 := by
    dsimp [threshold, k]; have := r.isLt; omega
  have hkj : k ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
  have har : a ≠ r := by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
  have hcr : c ≠ r := by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
  have hdr : d ≠ r := by
    intro h; have := congrArg Fin.val h; dsimp [d] at this
    split_ifs at this <;> omega
  have hdj : j.val + 1 < d.val := by
    dsimp [d]; split_ifs <;> have := r.isLt <;> omega
  intro hU
  apply hU j k
  refine ⟨a,r,c,d,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [flip_row_ne _ _ _ _ _ har]; simp [staircase, a]
  · rw [flip_col_ne _ _ _ _ _ hkj]; simp [staircase, a]
  · simp [flip, staircase, show ¬r.val ≤ threshold n j.val by omega]
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp only [staircase, htk, decide_eq_false_iff_not]; omega
  · rw [flip_row_ne _ _ _ _ _ hcr]; simp [staircase, c, ht]
  · rw [flip_col_ne _ _ _ _ _ hkj]; simp [staircase, c, htk]
  · rw [flip_row_ne _ _ _ _ _ hdr]
    simp only [staircase, ht, decide_eq_false_iff_not]; omega
  · rw [flip_col_ne _ _ _ _ _ hkj]
    simp only [staircase, htk, decide_eq_false_iff_not]; omega

theorem unrooted_sensitive {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    {q : Cell n m} (hq : q ∈ unrootedCells n m) :
    Distinct (flip (staircase n m) q) ∧ ¬UnrootedCompatible (flip (staircase n m) q) := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  refine ⟨candidate_flip_distinct hn hm p, ?_⟩
  simp only [unrootedParameters, rootedParameters, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp
  by_cases h : p.1.val < threshold n p.2.val
  · have hr : (candidateRow p.1 p.2).val = p.1.val := by simp [candidateRow, h]
    apply removal_not_unrooted hn hm (candidateRow p.1 p.2) p.2
    · simpa [hr] using h
    · unfold threshold at *; omega
  · have hr : (candidateRow p.1 p.2).val = p.1.val + 2 := by simp [candidateRow, h]
    apply addition_not_unrooted hn hm (candidateRow p.1 p.2) p.2
    · omega
    · omega

end DistinctRows
