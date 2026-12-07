module

public import PamPosteriorTrees.Defs

public section

open scoped BigOperators

namespace PamPosteriorTrees

private theorem forward_triangles (s : Fin 3) (p : Fin 4 → ℝ) (m : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : 0 ≤ m) : hasTriangles (treeQuartet s p m) := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  fin_cases s <;> norm_num [hasTriangles, triangle, treeQuartet, firstLeaf, secondLeaf] <;>
    (repeat' apply And.intro) <;> linarith

private theorem forward_sums (s : Fin 3) (p : Fin 4 → ℝ) (m : ℝ)
    (hm : 0 ≤ m) : fourPoint (blockSums id (treeQuartet s p m)) := by
  by_cases hzero : m = 0
  · subst m
    refine ⟨none, ?_⟩
    intro i
    fin_cases i <;> fin_cases s <;>
      norm_num [blockSums, treeQuartet, firstLeaf, secondLeaf] <;> ring
  · refine ⟨some s, ?_⟩
    have hmpos := lt_of_le_of_ne hm (Ne.symm hzero)
    constructor
    · intro j hj
      fin_cases s <;> fin_cases j <;>
        norm_num [blockSums, treeQuartet, firstLeaf, secondLeaf] at * <;> linarith
    · intro i hi j hj
      fin_cases s <;> fin_cases i <;> fin_cases j <;>
        norm_num [blockSums, treeQuartet, firstLeaf, secondLeaf] at * <;> ring

private theorem reconstruct_0 (d : QState ℝ) (ht : hasTriangles d)
    (hmin : blockSums id d 0 ≤ blockSums id d 1)
    (heq : blockSums id d 1 = blockSums id d 2) : Additive d := by
  let p : Fin 4 → ℝ := ![(d 0 false + d 1 false - d 2 true) / 2, (d 0 false + d 2 true - d 1 false) / 2,
    (d 0 true + d 1 false - d 2 false) / 2, (d 0 true + d 2 false - d 1 false) / 2]
  let m := (blockSums id d 1 - blockSums id d 0) / 2
  rcases ht with ⟨⟨ha, hb, hc⟩, ⟨hd, he, hf⟩, ⟨hg, hh, hi⟩, ⟨hj, hk, hl⟩⟩
  refine ⟨0, p, m, ?_, div_nonneg (sub_nonneg.mpr hmin) (by norm_num), ?_⟩
  · intro i
    fin_cases i <;> norm_num [p] <;> linarith
  · funext i b
    fin_cases i <;> cases b <;>
      norm_num [treeQuartet, p, m, blockSums, firstLeaf, secondLeaf] at heq ⊢ <;> linarith

private theorem reconstruct_1 (d : QState ℝ) (ht : hasTriangles d)
    (hmin : blockSums id d 1 ≤ blockSums id d 0)
    (heq : blockSums id d 0 = blockSums id d 2) : Additive d := by
  let p : Fin 4 → ℝ := ![(d 1 false + d 0 false - d 2 true) / 2, (d 1 true + d 0 false - d 2 false) / 2,
    (d 1 false + d 2 true - d 0 false) / 2, (d 1 true + d 2 false - d 0 false) / 2]
  let m := (blockSums id d 0 - blockSums id d 1) / 2
  rcases ht with ⟨⟨ha, hb, hc⟩, ⟨hd, he, hf⟩, ⟨hg, hh, hi⟩, ⟨hj, hk, hl⟩⟩
  refine ⟨1, p, m, ?_, div_nonneg (sub_nonneg.mpr hmin) (by norm_num), ?_⟩
  · intro i
    fin_cases i <;> norm_num [p] <;> linarith
  · funext i b
    fin_cases i <;> cases b <;>
      norm_num [treeQuartet, p, m, blockSums, firstLeaf, secondLeaf] at heq ⊢ <;> linarith

private theorem reconstruct_2 (d : QState ℝ) (ht : hasTriangles d)
    (hmin : blockSums id d 2 ≤ blockSums id d 0)
    (heq : blockSums id d 0 = blockSums id d 1) : Additive d := by
  let p : Fin 4 → ℝ := ![(d 2 false + d 0 false - d 1 true) / 2, (d 2 true + d 0 false - d 1 false) / 2,
    (d 2 true + d 1 false - d 0 false) / 2, (d 2 false + d 1 true - d 0 false) / 2]
  let m := (blockSums id d 0 - blockSums id d 2) / 2
  rcases ht with ⟨⟨ha, hb, hc⟩, ⟨hd, he, hf⟩, ⟨hg, hh, hi⟩, ⟨hj, hk, hl⟩⟩
  refine ⟨2, p, m, ?_, div_nonneg (sub_nonneg.mpr hmin) (by norm_num), ?_⟩
  · intro i
    fin_cases i <;> norm_num [p] <;> linarith
  · funext i b
    fin_cases i <;> cases b <;>
      norm_num [treeQuartet, p, m, blockSums, firstLeaf, secondLeaf] at heq ⊢ <;> linarith

theorem four_point_quartet (d : QState ℝ) (_hnonnegative : ∀ j b, 0 ≤ d j b) :
    Additive d ↔ hasTriangles d ∧ fourPoint (blockSums id d) := by
  constructor
  · rintro ⟨s, p, m, hp, hm, rfl⟩
    exact ⟨forward_triangles s p m hp hm, forward_sums s p m hm⟩
  · rintro ⟨ht, s, hs⟩
    cases s with
    | none =>
      exact reconstruct_0 d ht (hs 1).ge ((hs 1).trans (hs 2).symm)
    | some s =>
      obtain ⟨hmin, heq⟩ := hs
      fin_cases s
      · exact reconstruct_0 d ht (hmin 1 (by decide)).le (heq 1 (by decide) 2 (by decide))
      · exact reconstruct_1 d ht (hmin 0 (by decide)).le (heq 0 (by decide) 2 (by decide))
      · exact reconstruct_2 d ht (hmin 0 (by decide)).le (heq 0 (by decide) 1 (by decide))

end PamPosteriorTrees
