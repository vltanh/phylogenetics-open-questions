module

public import AnomalyScore.Signal
public import AnomalyScore.IntegerDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem together_iff {m : ℕ} (hm : 0 < m) (i j : ℕ) :
    together m i j = true ↔
      ((i : ℝ) / m < 1 / 3 ∧ (j : ℝ) / m < 1 / 3) ∨
      (1 / 3 < (i : ℝ) / m ∧ 1 / 3 < (j : ℝ) / m) := by
  have hm' : 0 < (m : ℝ) := by positivity
  rw [together,decide_eq_true_eq]
  simp only [div_lt_div_iff₀ hm' (by norm_num : (0 : ℝ) < 3),
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hm', one_mul]
  rw [mul_comm (i : ℝ), mul_comm (j : ℝ)]
  norm_cast

omit [Fintype X] in
theorem distinct_quartets {a b c d u v w : X}
    (h : ({a,b,c,d} : Finset X).card = 4)
    (k : ({a,u,v,w} : Finset X).card = 4) (hub : u ≠ b) :
    quartetTree a b c d h ≠ quartetTree a u v w k := by
  obtain ⟨_,hac,had,_,_,_⟩ := Finset.ne_of_card_four h
  obtain ⟨hau,_,_,_,_,_⟩ := Finset.ne_of_card_four k
  intro he
  have hin : {a,u} ∈ (quartetTree a b c d h).val := by
    rw [he,quartetTree_val]
    exact mem_insert_self _ _
  rw [quartetTree_val,mem_insert,mem_singleton] at hin
  rcases hin with h1 | h1
  · have hx : u ∈ ({a,b} : Finset X) := h1 ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [Ne.symm hau,hub] at hx
  · have hx : a ∈ ({c,d} : Finset X) := h1 ▸ mem_insert_self _ _
    simp [hac,had] at hx

theorem vote_eq (r : X) {m : ℕ} (hm : 0 < m) {p : QuartetTree X → ℝ}
    (hn : ∀ s : QuartetTree X, ∑ t ∈ treesOn s.taxa, p t = 1)
    {f : CountTable X} (hf : Encodes m f p) :
    countVotes r m f = ballots r (Winner (square p)) := by
  funext a y z
  by_cases h : ({a,y,r,z} : Finset X).card = 4
  · obtain ⟨hay,har,haz,hyr,hyz,hrz⟩ := Finset.ne_of_card_four h
    have h1 := card_four_of_ne haz har hay hrz.symm hyz.symm hyr.symm
    have h2 := card_four_of_ne har hay haz hyr.symm hrz hyz
    let s := quartetTree a y r z h
    let t := quartetTree a z r y h1
    let u := quartetTree a r y z h2
    have hn1 : t ≠ s := (distinct_quartets h h1 hyz.symm).symm
    have hn2 : u ≠ s := distinct_quartets h2 h hyr
    have hn3 : t ≠ u := distinct_quartets h1 h2 hrz
    have ht : t ∈ s.alternatives := by
      refine QuartetTree.mem_alternatives.mpr ⟨?_,hn1⟩
      simp only [s,t,quartetTree_taxa]
      ext
      simp
      tauto
    have hu : u ∈ s.alternatives := by
      refine QuartetTree.mem_alternatives.mpr ⟨?_,hn2⟩
      simp only [s,u,quartetTree_taxa]
      ext
      simp
      tauto
    have he : s.alternatives = {t,u} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · intro i hi
        rw [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      · rw [s.card_alternatives, card_pair hn3]
    apply Bool.eq_iff_iff.mpr
    rw [ballots_true h, winning_iff hn3 he (hn s), countVotes,Bool.and_eq_true,
      decide_eq_true_eq,and_iff_right h,together_iff hm,hf _ _ _ _ h1,hf _ _ _ _ h2]
  · simp [countVotes,ballots,h]

/-- `lem:counts` The integer count program agrees with reconstruction using frequencies. -/
theorem count_start_eq (r : X) {m : ℕ} (hm : 0 < m) {p : QuartetTree X → ℝ}
    (hn : ∀ s : QuartetTree X, ∑ t ∈ treesOn s.taxa, p t = 1)
    {f : CountTable X} (hf : Encodes m f p) :
    countStart r m f = start r p := by
  rw [countStart,vote_eq r hm hn hf,start]

end AnomalyScore
