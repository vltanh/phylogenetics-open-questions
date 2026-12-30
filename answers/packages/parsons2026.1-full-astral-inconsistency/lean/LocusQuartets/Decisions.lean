module

public import LocusQuartets.Short
public import LocusQuartets.Conjecture
public import LocusQuartets.Transition

@[expose] public noncomputable section

namespace LocusQuartets.Six

open LocusQuartets.Frame Filter Topology MeasureTheory
open scoped Classical

variable {B T : Tree} {Ω : Type*} {W : ℕ → Ω → Weights Taxon}

/-- A true-to-alternative comparison either involves a complete cherry,
opposes the grouped topology, or opposes the other mixed topology. -/
def comparisons (B T : Tree) (F J : ℝ) (b : Frame Taxon → ℝ) :=
  ∀ f, f.Shows B → if pairs.Whole f then 0 < b f
    else b f = if (cross f).Shows T then F else J

/-- A topology different from both resolutions either loses a cherry
or displays the third arrangement of the blocks. -/
theorem distinguishing (hb : TrueTree B) (ht : FalseTree T) {U : Tree}
    (h₁ : U ≠ B) (h₂ : U ≠ T) :
    ∃ f ∈ disagreements B U, pairs.Whole f ∨ ¬(cross f).Shows T := by
  by_cases h : pairs.Keeps U
  · rcases U.six_resolution (a:=0) (a':=1) (b:=4) (c:=2) (c':=3) (d:=5)
      (by decide) (by decide) (h false) (h true) with h' | h' | h'
    · exact (h₁ (unique_true ⟨h,h'⟩ hb)).elim
    · rw [← range_pairs] at h'
      exact (h₂ (unique_false ⟨h,h'⟩ ht)).elim
    · let f : Frame Taxon := ⟨0,4,5,2,by decide,by decide,by decide,by decide,by decide,by decide⟩
      refine ⟨f,mem_disagreements.mpr ⟨⟨_,hb.2,by decide,by decide,by decide,by decide⟩,
        ⟨_,h',by decide,by decide,by decide,by decide⟩⟩,.inr ?_⟩
      have hv := ht.2
      rw [range_pairs] at hv
      exact fun x => no_both x ⟨_,hv,by decide,by decide,by decide,by decide⟩
  · have he : (Set.range pairs)ᶜ.Nonempty := by rw [range_pairs]; exact ⟨4,by decide⟩
    obtain ⟨f,hf,hg,hw⟩ := hb.1.missing h he
    exact ⟨f, mem_disagreements.mpr ⟨hf,hg⟩,.inl hw⟩

variable {F J : ℝ} {b : Frame Taxon → ℝ}

theorem comparisons.true_positive (h : comparisons B T F J b) (hf : 0 < F) (hj : 0 < J)
    (f : Frame Taxon) (he : f.Shows B) : 0 < b f := by
  specialize h f he
  split at h
  · exact h
  · rw [h]
    split <;> assumption

theorem comparisons.tie_other (h : comparisons B T 0 J b) (hj : 0 < J)
    (hb : TrueTree B) (ht : FalseTree T) {U : Tree} (h₁ : U ≠ B) (h₂ : U ≠ T) :
    0 < ∑ f ∈ disagreements B U, b f := by
  apply Finset.sum_pos'
  · intro f he
    specialize h f (mem_disagreements.mp he).1
    split at h
    · exact h.le
    · rw [h]
      split <;> first | exact hj.le | exact le_rfl
  · obtain ⟨f,hf,hg⟩ := distinguishing hb ht h₁ h₂
    refine ⟨f,hf,?_⟩
    specialize h f (mem_disagreements.mp hf).1
    split at h
    · exact h
    next hw =>
      rw [h,ite_eq_right (hg.resolve_left hw)]
      exact hj

theorem comparisons.tie_zero (h : comparisons B T 0 J b) (ht : FalseTree T) :
    ∀ f ∈ disagreements B T, b f = 0 := by
  intro f hf
  obtain ⟨h₁,h₂⟩ := mem_disagreements.mp hf
  specialize h f h₁
  rwa [ite_eq_right (fun e => no_cross (ht.1.shows e) h₂),ite_eq_left h₂] at h

theorem sample_cross (f : Frame Taxon) (ω : Ω) (n : ℕ) :
    sampleMean (difference W f) ω n = -sampleMean (difference W (cross f)) ω n := by
  simp only [sampleMean,difference,← neg_div,← Finset.sum_neg_distrib,neg_sub]
  rfl

/-- Compare two alternatives by subtracting their margins to the true split. -/
theorem sample_third (f : Frame Taxon) (ω : Ω) (n : ℕ) :
    let g := cross (flip f)
    sampleMean (difference W f) ω n =
      sampleMean (difference W (flip g)) ω n - sampleMean (difference W g) ω n := by
  simp only [sampleMean,difference,← sub_div,← Finset.sum_sub_distrib,flip_weight]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = (_ - W i ω {f.x,f.z} {f.w,f.y}) - (_ - W i ω {f.x,f.y} {f.w,f.z})
  rw [Set.pair_comm f.w f.y,Set.pair_comm f.w f.z]
  simp only [sub_sub_sub_cancel_left]
  rfl

private theorem block_conflict (x y z w : Taxon)
    (hxy : x ≠ y) (hzw : z ≠ w) (hp : ¬pairs.Together x y)
    (hx : x ∈ Set.range pairs) (hy : y ∈ Set.range pairs)
    (hz : z ∉ Set.range pairs) (hw : w ∉ Set.range pairs) :
    let A := ({0,1,4} : Set Taxon)
    (x ∈ A ∧ z ∈ A ∧ y ∉ A ∧ w ∉ A) ∨ (y ∈ A ∧ w ∈ A ∧ x ∉ A ∧ z ∉ A) ∨
    (x ∈ A ∧ w ∈ A ∧ y ∉ A ∧ z ∉ A) ∨ (y ∈ A ∧ z ∈ A ∧ x ∉ A ∧ w ∉ A) := by
  simp only [range_pairs,Pairs.Together,Bool.exists_bool,Set.mem_insert_iff,
    Set.mem_singleton_iff] at *
  simp [pairs] at hp
  grind

theorem distinct_on_blocks (hb : TrueTree B) (ht : FalseTree T) (f : Frame Taxon)
    (hs : f.Shows T) (he : ¬pairs.Whole f) : ¬ f.Shows B := by
  have sep (g : Frame Taxon) (hg : ¬pairs.Whole g) (hB : g.Shows B)
      (hx : g.x ∈ Set.range pairs) (hy : g.y ∈ Set.range pairs)
      (hz : g.z ∉ Set.range pairs) (hw : g.w ∉ Set.range pairs) : False := by
    rcases block_conflict _ _ _ _ g.xy g.zw (fun h => hg (.inl h)) hx hy hz hw with h|h|h|h
    · exact no_cross hB ⟨_,hb.2,h⟩
    · exact no_cross hB (Geometry.Topology.Displays.symm ⟨_,hb.2,h⟩)
    · exact no_other hB ⟨_,hb.2,h⟩
    · exact no_other hB (Geometry.Topology.Displays.symm ⟨_,hb.2,h⟩)
  intro hB
  have hc := false_preference ht f hs he
  have hv : (f.x ∈ Set.range pairs ∧ f.y ∈ Set.range pairs ∧ f.z ∉ Set.range pairs ∧
      f.w ∉ Set.range pairs) ∨ (f.x ∉ Set.range pairs ∧ f.y ∉ Set.range pairs ∧
        f.z ∈ Set.range pairs ∧ f.w ∈ Set.range pairs) := by
    by_cases hx : f.x ∈ Set.range pairs <;> by_cases hy : f.y ∈ Set.range pairs <;>
      by_cases hz : f.z ∈ Set.range pairs <;> by_cases hw : f.w ∈ Set.range pairs <;>
      first | solve | simp [hx,hy,hz,hw]
            | norm_num [Pairs.profile,Profile.preference,hx,hy,hz,hw] at hc
  rcases hv with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact sep f he hB a b c d
  · let g : Frame Taxon := ⟨f.z,f.w,f.x,f.y,f.zw,f.xy,f.xz.symm,f.yz.symm,f.xw.symm,f.yw.symm⟩
    exact sep g (fun e => he (Or.symm e)) (Geometry.Topology.Displays.symm hB) c d a b

theorem comparisons.false_positive (h : comparisons B T F J b)
    (hf : F < 0) (hj : 0 < J) (hb : TrueTree B) (ht : FalseTree T)
    {ω : Ω} (hw : ∀ f : Frame Taxon, f.Shows B →
      Tendsto (sampleMean (difference W f) ω) atTop (𝓝 (b f))) (f : Frame Taxon)
    (hs : f.Shows T) : ∀ᶠ n in atTop, 0 < sampleMean (difference W f) ω n := by
  by_cases he : pairs.Whole f
  · have hg := hb.1.shows he
    have pos := h f hg
    rw [ite_eq_left he] at pos
    exact (tendsto_order.mp (hw f hg)).1 0 pos
  have hsame := distinct_on_blocks hb ht f hs he
  rcases (f.one_of B).resolve_left hsame with hc | ho
  · have hn : ¬ pairs.Whole (cross f) := fun e => no_cross hs (ht.1.shows e)
    have hk := h (cross f) hc
    rw [ite_eq_right hn,ite_eq_left (show (cross (cross f)).Shows T from hs)] at hk
    filter_upwards [(tendsto_order.mp (hw _ hc)).2 0 (hk.trans_lt hf)] with n hneg
    rw [sample_cross]
    exact neg_pos.mpr hneg
  · let g := cross (flip f)
    have hm : (cross g).Shows T := (f.flip_iff T).mpr hs
    have hn : ¬ pairs.Whole g := fun e => no_cross (ht.1.shows e) hm
    have hh := h g ho
    rw [ite_eq_right hn,ite_eq_left hm] at hh
    have hg := (g.flip_iff B).mpr ho
    have h' := h (flip g) hg
    rw [ite_eq_right (mt (pairs.whole_flip g).mp hn),ite_eq_right (no_both hm)] at h'
    filter_upwards [(tendsto_order.mp (hw g ho)).2 0 (hh.trans_lt hf),
      (tendsto_order.mp (hw _ hg)).1 0 (hj.trans_eq h'.symm)] with n h₁ h₂
    rw [sample_third]
    exact sub_pos.mpr (h₁.trans h₂)

end LocusQuartets.Six
