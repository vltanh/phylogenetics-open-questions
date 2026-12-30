module

public import IExtrema.Defs
import all IExtrema.Defs

public noncomputable section
namespace IExtrema

def scoreBounds (t : Summary) : Prop :=
  0 ≤ t.corrected ∧ t.corrected ≤ t.score ∧ t.score ≤ (t.eligible : ℚ) ∧ t.score / 2 ≤ t.corrected

theorem shapesAt_leaf_count {h n : ℕ} {t : Summary} (ht : t ∈ shapesAt h n) :
    t.leaves = n ∧ 0 < n := by
  cases h with
  | zero =>
    simp only [shapesAt] at ht
    split at ht
    · subst n
      rw [Finset.mem_singleton] at ht
      subst t
      decide
    · exact False.elim (Finset.notMem_empty _ ht)
  | succ h =>
    by_cases hn : n = 1
    · subst n
      have he : t = leaf := by simpa [shapesAt] using ht
      subst t
      decide
    · simp only [shapesAt, dite_eq_right hn] at ht
      obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.mp ht
      exact ⟨(Finset.mem_filter.mp hm).2, by have he := Finset.mem_Icc.mp hk; omega⟩

theorem leaf_mem_shapesAt (h : ℕ) : leaf ∈ shapesAt h 1 := by
  cases h <;> simp [shapesAt]

private theorem root_score_bounds {cs : List Summary}
    (hp : ∀ t ∈ cs, 0 < t.leaves) :
    let n := (cs.map Summary.leaves).sum
    let eligible := if cs.length = 2 ∧ 4 ≤ n then (1 : ℕ) else 0
    let j := (cs.map Summary.leaves).foldl max 0
    let score : ℚ := if eligible = 0 then 0 else ((j-(n+1)/2 : ℕ) : ℚ)/(n-1-(n+1)/2 : ℕ)
    0 ≤ score ∧ score ≤ (eligible : ℚ) := by
  dsimp
  by_cases he : cs.length = 2 ∧ 4 ≤ (cs.map Summary.leaves).sum
  · simp only [he]
    obtain ⟨h₂, _⟩ := he
    obtain ⟨u, v, rfl⟩ : ∃ u v, cs = [u, v] := by
      cases cs with
      | nil => simp at h₂
      | cons u rest =>
        cases rest with
        | nil => simp at h₂
        | cons v tail =>
          have ht : tail.length = 0 := by simp only [List.length_cons] at h₂; omega
          rw [List.length_eq_zero_iff.mp ht]
          exact ⟨u, v, rfl⟩
    have hu := hp u (by simp)
    have hv := hp v (by simp)
    have hj : max u.leaves v.leaves ≤ u.leaves + v.leaves - 1 := by omega
    simp only [List.map_cons, List.map_nil, List.foldl_cons, zero_max, List.foldl_nil,
      List.sum_cons, List.sum_nil, add_zero]
    constructor
    · positivity
    · apply div_le_one_of_le₀
      · exact_mod_cast Nat.sub_le_sub_right hj ((u.leaves + v.leaves + 1) / 2)
      · positivity
  · simp [he]

private theorem child_score_bounds {cs : List Summary}
    (h : ∀ t ∈ cs, scoreBounds t) :
    0 ≤ (cs.map Summary.corrected).sum ∧
    (cs.map Summary.corrected).sum ≤ (cs.map Summary.score).sum ∧
    (cs.map Summary.score).sum ≤ ((cs.map Summary.eligible).sum : ℚ) ∧
    (cs.map Summary.score).sum / 2 ≤ (cs.map Summary.corrected).sum := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    refine ⟨add_nonneg ha.1 hs.1, add_le_add ha.2.1 hs.2.1, add_le_add ha.2.2.1 hs.2.2.1, ?_⟩
    linarith [ha.2.2.2, hs.2.2.2]

theorem graft_score_bounds (cs : List Summary) (hp : ∀ t ∈ cs, 0 < t.leaves)
    (hs : ∀ t ∈ cs, scoreBounds t) : scoreBounds (graft cs) := by
  let n := (cs.map Summary.leaves).sum
  let eligible : ℕ := if cs.length = 2 ∧ 4 ≤ n then 1 else 0
  let j := (cs.map Summary.leaves).foldl max 0
  let score : ℚ := if eligible = 0 then 0 else ((j-(n+1)/2 : ℕ) : ℚ)/(n-1-(n+1)/2 : ℕ)
  let corrected := if n % 2 = 0 then (n - 1 : ℚ) / n * score else score
  have hroot : 0 ≤ score ∧ score ≤ (eligible : ℚ) := root_score_bounds hp
  have hu : 0 ≤ corrected ∧ corrected ≤ score ∧ score / 2 ≤ corrected := by
    by_cases hn : n < 2
    · have hk : eligible = 0 := by simp [eligible, show ¬4 ≤ n by omega]
      have hz : score = 0 := by simp [score, hk]
      simp [corrected, hz]
    · have hnq : (2 : ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have hnpos : 0 < (n : ℚ) := by linarith
      have hmul : (1/2 : ℚ) ≤ ((n : ℚ) - 1) / n := (le_div_iff₀ hnpos).mpr (by linarith)
      have hle : ((n : ℚ) - 1) / n ≤ 1 := (div_le_iff₀ hnpos).mpr (by linarith)
      unfold corrected
      split
      · refine ⟨mul_nonneg (by linarith) hroot.1, mul_le_of_le_one_left hroot.1 hle, ?_⟩
        have hscale := mul_le_mul_of_nonneg_right hmul hroot.1
        linarith
      · exact ⟨hroot.1, le_rfl, by linarith [hroot.1]⟩
  have hc := child_score_bounds hs
  change 0 ≤ corrected + (cs.map Summary.corrected).sum ∧
    corrected + (cs.map Summary.corrected).sum ≤ score + (cs.map Summary.score).sum ∧
    score + (cs.map Summary.score).sum ≤ ((eligible + (cs.map Summary.eligible).sum : ℕ) : ℚ) ∧
    (score + (cs.map Summary.score).sum) / 2 ≤ corrected + (cs.map Summary.corrected).sum
  rw [Nat.cast_add]
  refine ⟨add_nonneg hu.1 hc.1, add_le_add hu.2.1 hc.2.1, add_le_add hroot.2 hc.2.2.1, ?_⟩
  linarith [hu.2.2, hc.2.2.2]

theorem shapesAt_score_bounds {h n : ℕ} {t : Summary} (ht : t ∈ shapesAt h n) :
    scoreBounds t := by
  induction h generalizing n t with
  | zero =>
    simp only [shapesAt] at ht
    split at ht
    · rw [Finset.mem_singleton] at ht
      subst t
      norm_num [scoreBounds, leaf]
    · exact False.elim (Finset.notMem_empty _ ht)
  | succ h ih =>
    by_cases hn : n = 1
    · subst n
      have he : t = leaf := by simpa [shapesAt] using ht
      subst t
      norm_num [scoreBounds, leaf]
    · simp only [shapesAt, dite_eq_right hn] at ht
      obtain ⟨k, _, hmem⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
      apply graft_score_bounds
      · intro child hm
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
        obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hf i)
        obtain ⟨he, hp⟩ := shapesAt_leaf_count hs
        exact he.symm ▸ hp
      · intro child hm
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
        obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hf i)
        exact ih hs

end IExtrema
