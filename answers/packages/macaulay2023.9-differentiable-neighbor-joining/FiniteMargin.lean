module
public import HardTrace
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public noncomputable section
namespace NeighborGradient
open Finset DecoderFibres.NJ Filter
open scoped Topology

private def localGaps (s : Finset Pair) (q : Pair→ℝ) :=
  (s\best s q).biUnion fun i=>(best s q).image fun a=>q i-q a

private def gaps : ℕ→List ℕ→ℕ→Table ℝ→Finset ℝ
  | 0,_,_,_ => ∅
  | k+1,live,u,d =>
    let s := (pairs live).toFinset
    let q := score live d
    localGaps s q ∪ (best s q).biUnion (fun p=>gaps k (next live p u) (u+1) (reduce d p u))

private theorem positive_gaps (k live u d) : ∀ z∈gaps k live u d,0<z := by
  induction k generalizing live u d with
  | zero => simp [gaps]
  | succ k ih =>
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,hi,inner⟩ := mem_biUnion.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp inner
      have hm := mem_filter.mp ha
      have ii := mem_sdiff.mp hi
      apply sub_pos.mpr
      apply lt_of_le_of_ne (hm.2 i ii.1)
      intro e
      exact ii.2 (mem_filter.mpr ⟨ii.1,fun j hj=>e ▸ hm.2 j hj⟩)
    · obtain ⟨p,_,sub⟩:=mem_biUnion.mp h
      exact ih _ _ _ _ sub

private def maxOptions : ℕ→List ℕ→ℕ→Table ℝ→ℕ
  | 0,_,_,_ => 0
  | k+1,live,u,d =>
    let s := (pairs live).toFinset
    let g := best s (score live d)
    max (s\g).card (g.sup fun p=>maxOptions k (next live p u) (u+1) (reduce d p u))

private theorem has_margin (k live u d B δ)
    (b : maxOptions k live u d≤B) (low : ∀ z∈gaps k live u d, δ≤z) :
    Margin B δ k live u d := by
  induction k generalizing live u d with
  | zero => trivial
  | succ k ih =>
    intro _
    obtain ⟨localB,restB⟩ := max_le_iff.mp b
    refine ⟨localB,?_,?_⟩
    · intro i hi a ha; apply low; exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ ha⟩)
    · intro p hp
      apply ih _ _ _ ((Finset.le_sup hp).trans restB)
      intro z hz
      exact low z (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,hz⟩))

/-- At a fixed dissimilarity table every non-minimal strict comparison belongs
to a finite set of positive gaps, including in the presence of ties. -/
theorem exists_margin (k live u d) : ∃ B δ,0<δ ∧ Margin B δ k live u d := by
  let s := insert 1 (gaps k live u d)
  have ne : s.Nonempty := insert_nonempty ..
  refine ⟨maxOptions k live u d,s.min' ne,?_,has_margin _ _ _ _ _ _ le_rfl (?_)⟩
  · have mem := s.min'_mem ne
    rcases mem_insert.mp mem with e|e
    · rw [e]; norm_num
    · exact positive_gaps _ _ _ _ _ e
  · intro z hz
    exact s.min'_le z (mem_insert_of_mem hz)

/-- Unconditional fixed-input cold limit of every bounded tree statistic. -/
theorem cold_limit (lo hi : ℝ) (lh : lo≤hi) (reward : List Pair→ℝ)
    (range : ∀ tr,lo≤reward tr ∧ reward tr≤hi) (k rev live u d) :
    Tendsto (fun β=>walk β reward k rev live u d) atTop (𝓝 (hardWalk reward k rev live u d)) := by
  obtain ⟨B,δ,pos,cert⟩ := exists_margin k live u d
  have vanish : Tendsto (fun β:ℝ=>Real.exp (-β*δ)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [neg_mul,Function.comp_def,id_eq] using (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const pos))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg)
    (g:=fun β:ℝ=>(hi-lo)*k*(B*Real.exp (-β*δ)))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with β h
    exact temperature_bound β δ lo hi h lh B reward range k rev live u d cert
  · simpa using (vanish.const_mul (B:ℝ)).const_mul ((hi-lo)*k)

end NeighborGradient
