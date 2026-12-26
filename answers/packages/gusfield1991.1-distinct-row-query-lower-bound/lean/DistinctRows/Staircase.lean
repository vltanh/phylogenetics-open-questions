module

public import DistinctRows.Defs

@[expose] public section

namespace DistinctRows

theorem staircase_rooted (n m : ℕ) : RootedCompatible (staircase n m) := by
  intro j k
  rcases le_total (threshold n j.val) (threshold n k.val) with h | h
  · left
    intro i hi
    simp only [staircase, decide_eq_true_eq] at hi ⊢
    omega
  · right; left
    intro i hi
    simp only [staircase, decide_eq_true_eq] at hi ⊢
    omega

theorem rooted_implies_unrooted {n m : ℕ} {M : Matrix n m}
    (h : RootedCompatible M) : UnrootedCompatible M := by
  intro j k ⟨a,b,c,d,ha,hak,hb,hbk,hc,hck,hd,hdk⟩
  rcases h j k with h | h | h
  · have := h b hb; simp_all
  · have := h c hck; simp_all
  · exact h a ⟨ha,hak⟩

theorem staircase_distinct {n m : ℕ} (hm : n - 1 ≤ m) :
    Distinct (staircase n m) := by
  intro i k he
  apply Fin.ext
  by_contra hne
  have separation : ∀ a b : Fin n, a.val < b.val →
      staircase n m a ≠ staircase n m b := by
    intro a b hab hab'
    have ham : a.val < m := by omega
    let j : Fin m := ⟨a.val, ham⟩
    have hj : threshold n j.val = a.val := by
      dsimp [threshold, j]; omega
    have hz := congrFun hab' j
    simp only [staircase, hj, le_refl, decide_true] at hz
    have hn : ¬b.val ≤ a.val := by omega
    simp [hn] at hz
  rcases lt_or_gt_of_ne hne with h | h
  · exact separation i k h he
  · exact separation k i h he.symm

theorem candidateCell_injective {n m : ℕ} :
    Function.Injective (@candidateCell n m) := by
  intro p q h
  have hj : p.2 = q.2 := by
    simpa only [candidateCell] using congrArg (fun z : Cell n m => z.2) h
  have hi : (candidateRow p.1 p.2).val = (candidateRow q.1 q.2).val :=
    congrArg (fun z => z.1.val) h
  apply Prod.ext
  · apply Fin.ext
    simp only [candidateRow, hj] at hi
    split_ifs at hi <;> omega
  · exact hj

theorem rootedParameters_card {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m) :
    (rootedParameters n m).card = (n - 2) * m - 1 := by
  let p : Fin (n-2) × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have he : rootedParameters n m = Finset.univ.erase p := by
    ext q
    rcases q with ⟨a,j⟩
    simp [rootedParameters, p, Prod.mk.injEq, Fin.ext_iff]
  rw [he, Finset.card_erase_of_mem (Finset.mem_univ p)]
  simp

theorem rootedCells_card {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m) :
    (rootedCells n m).card = (n - 2) * m - 1 := by
  rw [rootedCells, Finset.card_image_of_injective _ candidateCell_injective]
  exact rootedParameters_card hn hm

theorem unrootedParameters_card {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m) :
    (unrootedParameters n m).card = (n - 2) * m - 2 := by
  let p : Fin (n-2) × Fin m := (⟨n-3, by omega⟩, ⟨n-3, by omega⟩)
  have he : unrootedParameters n m = (rootedParameters n m).erase p := by
    ext q
    rcases q with ⟨a,j⟩
    simp only [unrootedParameters, Finset.mem_filter, Finset.mem_erase, ne_eq,
      p, Prod.mk.injEq, Fin.ext_iff]
    tauto
  have hp : p ∈ rootedParameters n m := by
    simp only [rootedParameters, Finset.mem_filter, Finset.mem_univ, true_and, p]
    omega
  rw [he, Finset.card_erase_of_mem hp, rootedParameters_card hn hm]
  omega

theorem unrootedCells_card {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m) :
    (unrootedCells n m).card = (n - 2) * m - 2 := by
  rw [unrootedCells, Finset.card_image_of_injective _ candidateCell_injective]
  exact unrootedParameters_card hn hm

theorem not_rooted_of_three {n m : ℕ} {M : Matrix n m}
    (j k : Fin m) (a b c : Fin n)
    (ha : M a j = true) (hak : M a k = true)
    (hb : M b j = true) (hbk : M b k = false)
    (hc : M c j = false) (hck : M c k = true) : ¬ RootedCompatible M := by
  intro h
  rcases h j k with h | h | h
  · have := h b hb; simp_all
  · have := h c hck; simp_all
  · exact h a ⟨ha,hak⟩

theorem flip_row_ne {n m : ℕ} (M : Matrix n m) (r i : Fin n) (j k : Fin m)
    (h : i ≠ r) : flip M (r,j) i k = M i k := by
  simp [flip, h]

theorem flip_col_ne {n m : ℕ} (M : Matrix n m) (r i : Fin n) (j k : Fin m)
    (h : k ≠ j) : flip M (r,j) i k = M i k := by
  simp [flip, h]

/-- A monotone Boolean row cannot coincide with a row containing a 1 before a 0. -/
theorem staircase_ne_inversion {n m : ℕ} (v : Fin m → Bool) (j k : Fin m)
    (hjk : j.val < k.val) (hj : v j = true) (hk : v k = false) :
    ∀ i, v ≠ staircase n m i := by
  intro i he
  rw [he] at hj hk
  simp only [staircase, decide_eq_true_eq] at hj
  have hmono : threshold n j.val ≤ threshold n k.val := by
    unfold threshold; omega
  have : staircase n m i k = true := by simp [staircase]; omega
  simp_all

end DistinctRows
