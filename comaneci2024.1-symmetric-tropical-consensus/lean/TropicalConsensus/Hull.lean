module

public import TropicalConsensus.Regularity

@[expose] public section

namespace TropicalConsensus

open Finset Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {σ : Type*} [Fintype σ] [Nonempty σ]

lemma hullProject_mem (v : σ → ι → ℝ) (x : ι → ℝ) : InHull v (hullProject v x) := by
  refine ⟨fun s => -peak (fun j => v s j - x j), fun i => ?_⟩
  simp [hullProject, sub_eq_add_neg]

lemma hullProject_le (v : σ → ι → ℝ) (x : ι → ℝ) : hullProject v x ≤ x := by
  intro i
  apply peak_le
  intro s
  have h := le_peak (fun j => v s j - x j) i
  linarith

lemma le_hullProject (v : σ → ι → ℝ) {x y : ι → ℝ}
    (hy : InHull v y) (hyx : y ≤ x) : y ≤ hullProject v x := by
  obtain ⟨a, ha⟩ := hy
  intro i
  rw [ha i]
  apply peak_mono
  intro s
  have hp : peak (fun j => v s j - x j) ≤ -a s := by
    apply peak_le
    intro j
    have h := le_peak (fun t => v t j + a t) s
    rw [← ha j] at h
    have hj := hyx j
    linarith
  linarith

lemma hullProject_fixed (v : σ → ι → ℝ) {x : ι → ℝ} (hx : InHull v x) :
    hullProject v x = x :=
  le_antisymm (hullProject_le v x) (le_hullProject v hx le_rfl)

lemma hullProject_sample (v : σ → ι → ℝ) (s : σ) : hullProject v (v s) = v s := by
  apply le_antisymm (hullProject_le v (v s))
  intro i
  have h := le_peak (fun t => v t i - peak (fun j => v t j - v s j)) s
  simpa [hullProject] using h

lemma InHull.shift {v : σ → ι → ℝ} {x : ι → ℝ} (hx : InHull v x) (c : ℝ) :
    InHull v (shift x c) := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨fun s => a s + c, fun i => ?_⟩
  have he : (fun s => v s i + (a s + c)) = TropicalConsensus.shift (fun s => v s i + a s) c := by
    funext s; simp [TropicalConsensus.shift, add_assoc]
  rw [he, peak_shift, ← ha i]
  rfl

lemma hullProject_mono (v : σ → ι → ℝ) {x y : ι → ℝ} (h : x ≤ y) :
    hullProject v x ≤ hullProject v y :=
  le_hullProject v (hullProject_mem v x) ((hullProject_le v x).trans h)

lemma hullProject_shift (v : σ → ι → ℝ) (x : ι → ℝ) (c : ℝ) :
    hullProject v (shift x c) = shift (hullProject v x) c := by
  apply le_antisymm
  · have hm := (hullProject_mem v (shift x c)).shift (-c)
    have hb : shift (hullProject v (shift x c)) (-c) ≤ x := by
      intro i
      have h := hullProject_le v (shift x c) i
      dsimp [shift] at *
      linarith
    have hl := le_hullProject v hm hb
    intro i
    have h := hl i
    dsimp [shift] at *
    linarith
  · apply le_hullProject v ((hullProject_mem v x).shift c)
    intro i
    exact add_le_add (hullProject_le v x i) le_rfl

lemma hullProject_nonexpansive (v : σ → ι → ℝ) (x y : ι → ℝ) :
    tropicalDist (hullProject v x) (hullProject v y) ≤ tropicalDist x y := by
  have hxy : x ≤ shift y (peak (fun i => x i - y i)) := by
    intro i
    have h := le_peak (fun i => x i - y i) i
    dsimp [shift]
    linarith
  have hyx : y ≤ shift x (peak (fun i => y i - x i)) := by
    intro i
    have h := le_peak (fun i => y i - x i) i
    dsimp [shift]
    linarith
  have hp := hullProject_mono v hxy
  have hq := hullProject_mono v hyx
  rw [hullProject_shift] at hp hq
  apply add_le_add
  · apply peak_le
    intro i
    have h := hp i
    dsimp [shift] at h
    linarith
  · apply peak_le
    intro i
    have h := hq i
    dsimp [shift] at h
    linarith

lemma hullProject_fw (v : σ → ι → ℝ) {x : ι → ℝ} (hx : IsFW v x) :
    IsFW v (hullProject v x) := by
  have h : loss v (hullProject v x) ≤ loss v x := by
    apply Finset.sum_le_sum
    intro s _
    have hd := hullProject_nonexpansive v x (v s)
    simpa [hullProject_sample] using hd
  intro y
  exact h.trans (hx y)

theorem hullConsensus_spec (v : σ → ι → ℝ) :
    IsGreatest {x | InHull v x ∧ IsFW v x ∧ x ≤ 0} (hullConsensus v) := by
  have hg := greatestFW_spec v
  refine ⟨⟨hullProject_mem v _, hullProject_fw v hg.1.1,
    (hullProject_le v _).trans hg.1.2⟩, ?_⟩
  intro y hy
  exact le_hullProject v hy.1 (hg.2 hy.2)

theorem hullConsensus_peak (v : σ → ι → ℝ) : peak (hullConsensus v) = 0 := by
  have hc := hullConsensus_spec v
  have hle : peak (hullConsensus v) ≤ 0 := peak_le (fun i => hc.1.2.2 i)
  let z := shift (hullConsensus v) (-peak (hullConsensus v))
  have hz : InHull v z ∧ IsFW v z ∧ z ≤ 0 := by
    refine ⟨hc.1.1.shift _, hc.1.2.1.shift _, fun i => ?_⟩
    have h := le_peak (hullConsensus v) i
    dsimp [z, shift]
    linarith
  have hzle := hc.2 hz
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := hzle i
  dsimp [z, shift] at hi
  linarith

theorem hullConsensus_unanimity (u : ι → ℝ) (hn : peak u = 0) :
    hullConsensus (fun _ : σ => u) = u := by
  let v : σ → ι → ℝ := fun _ => u
  have hc := hullConsensus_spec v
  have hzero : loss v u = 0 := by simp [loss, v]
  have hcle : loss v (hullConsensus v) ≤ 0 := by simpa [hzero] using hc.1.2.1 u
  obtain ⟨s⟩ := ‹Nonempty σ›
  have hdle := (tropicalDist_le_loss v (hullConsensus v) s).trans hcle
  have hd : tropicalDist (hullConsensus v) u = 0 :=
    le_antisymm hdle (tropicalDist_nonneg _ _)
  apply eq_of_tropicalDist_zero_of_peak_eq hd
  rw [hullConsensus_peak v, hn]

lemma InHull.reindex {v : σ → ι → ℝ} {x : ι → ℝ} (hx : InHull v x)
    (e : Equiv.Perm ι) : InHull (fun s i => v s (e i)) (fun i => x (e i)) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, fun i => ha (e i)⟩

lemma inHull_anonymous (v : σ → ι → ℝ) (e : Equiv.Perm σ) (x : ι → ℝ) :
    InHull (fun s => v (e s)) x ↔ InHull v x := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun s => a (e.symm s), fun i => ?_⟩
    rw [ha i]
    have h := peak_reindex (fun s => v s i + a (e.symm s)) e
    simpa only [Equiv.symm_apply_apply] using h
  · rintro ⟨a, ha⟩
    refine ⟨fun s => a (e s), fun i => ?_⟩
    rw [ha i]
    exact (peak_reindex (fun s => v s i + a s) e).symm

theorem hullConsensus_anonymity (v : σ → ι → ℝ) (e : Equiv.Perm σ) :
    hullConsensus (fun s => v (e s)) = hullConsensus v := by
  have ha := hullConsensus_spec (fun s => v (e s))
  have hb := hullConsensus_spec v
  have he : ∀ x, IsFW (fun s => v (e s)) x ↔ IsFW v x := by
    intro x
    simp only [IsFW, loss_anonymous]
  apply le_antisymm
  · exact hb.2 ⟨(inHull_anonymous v e _).1 ha.1.1, (he _).1 ha.1.2.1, ha.1.2.2⟩
  · exact ha.2 ⟨(inHull_anonymous v e _).2 hb.1.1, (he _).2 hb.1.2.1, hb.1.2.2⟩

theorem hullConsensus_neutrality (v : σ → ι → ℝ) (e : Equiv.Perm ι) :
    hullConsensus (fun s i => v s (e i)) = fun i => hullConsensus v (e i) := by
  have hb := hullConsensus_spec v
  have ha := hullConsensus_spec (fun s i => v s (e i))
  apply le_antisymm
  · let y := hullConsensus (fun s i => v s (e i))
    have hmy : InHull v (fun i => y (e.symm i)) := by
      have h := ha.1.1.reindex e.symm
      simpa only [Equiv.apply_symm_apply] using h
    have hfy : IsFW v (fun i => y (e.symm i)) := by
      have h := ha.1.2.1.reindex e.symm
      simpa only [Equiv.apply_symm_apply] using h
    have hy := hb.2 ⟨hmy, hfy, fun i => ha.1.2.2 (e.symm i)⟩
    intro i
    simpa [y] using hy (e i)
  · exact ha.2 ⟨hb.1.1.reindex e, hb.1.2.1.reindex e, fun i => hb.1.2.2 (e i)⟩

lemma inHull_shift_sample (v : σ → ι → ℝ) (c : σ → ℝ) (x : ι → ℝ) :
    InHull (fun s => shift (v s) (c s)) x ↔ InHull v x := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun s => c s + a s, fun i => ?_⟩
    rw [ha i]
    congr 1
    funext s
    simp [shift, add_assoc]
  · rintro ⟨a, ha⟩
    refine ⟨fun s => a s - c s, fun i => ?_⟩
    rw [ha i]
    congr 1
    funext s
    dsimp [shift]
    ring

/-- The rule is well-defined on projective input classes, independently for each sample point. -/
theorem hullConsensus_shift_sample (v : σ → ι → ℝ) (c : σ → ℝ) :
    hullConsensus (fun s => shift (v s) (c s)) = hullConsensus v := by
  have ha := hullConsensus_spec (fun s => shift (v s) (c s))
  have hb := hullConsensus_spec v
  have he : ∀ x, IsFW (fun s => shift (v s) (c s)) x ↔ IsFW v x := by
    intro x
    simp only [IsFW, loss, tropicalDist_shift_right]
  apply le_antisymm
  · exact hb.2 ⟨(inHull_shift_sample v c _).1 ha.1.1, (he _).1 ha.1.2.1, ha.1.2.2⟩
  · exact ha.2 ⟨(inHull_shift_sample v c _).2 hb.1.1, (he _).2 hb.1.2.1, hb.1.2.2⟩

lemma InHull.preserves_lt {v : σ → ι → ℝ} {x : ι → ℝ} (hx : InHull v x)
    {i j : ι} (h : ∀ s, v s i < v s j) : x i < x j := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨s, hs⟩ := peak_attained (fun t => v t i + a t)
  rw [ha i, ha j, ← hs]
  have hslt : v s i + a s < v s j + a s := by linarith [h s]
  exact hslt.trans_le (le_peak (fun t => v t j + a t) s)

lemma InHull.preserves_le {v : σ → ι → ℝ} {x : ι → ℝ} (hx : InHull v x)
    {i j : ι} (h : ∀ s, v s i ≤ v s j) : x i ≤ x j := by
  obtain ⟨a, ha⟩ := hx
  rw [ha i, ha j]
  exact peak_mono (fun s => add_le_add (h s) le_rfl)

theorem hullConsensus_pareto (v : σ → ι → ℝ) {i j : ι}
    (h : ∀ s, v s i < v s j) : hullConsensus v i < hullConsensus v j :=
  (hullConsensus_spec v).1.1.preserves_lt h

theorem hullConsensus_copareto (v : σ → ι → ℝ) {i j : ι}
    (h : ∀ s, ¬ v s i < v s j) : ¬ hullConsensus v i < hullConsensus v j := by
  apply not_lt_of_ge
  exact (hullConsensus_spec v).1.1.preserves_le (fun s => le_of_not_gt (h s))

end TropicalConsensus
