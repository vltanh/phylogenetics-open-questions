module

public import RootBlob.ProcessEdge
public import RootBlob.PeelDefs

@[expose] public section

noncomputable section

namespace RootBlob.Process

theorem Span.length_nonneg (e : Span) : 0 ≤ e.length := by
  cases e with
  | ordinary _ ht => exact ht
  | trapped N μ u v => exact (N.effective_bounds μ u v).1

theorem Span.path_nonneg (l : List Span) : 0 ≤ (l.map Span.length).sum := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih => exact add_nonneg e.length_nonneg ih

namespace Peel

theorem weight_nonneg (x : Peel) (i : Topology) : 0 ≤ x.weight i := by
  induction x with
  | tree j path =>
    rw [weight]
    split
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Span.path_nonneg path)))
    · exact le_rfl
  | split p hp hp' _ _ hl hr =>
    exact add_nonneg (mul_nonneg hp.le hl) (mul_nonneg (sub_nonneg.mpr hp'.le) hr)
  | cycle _ _ => exact le_rfl

theorem positive_displayed {x : Peel} {i : Topology} (h : x.Positive i) : x.Displays i := by
  induction x with
  | tree _ _ => exact h.1
  | split _ _ _ _ _ hl hr => exact Or.imp hl hr h
  | cycle _ _ => exact False.elim h

/-- `lem:peel` Positive resolved mass is equivalent to a positive-length occurrence. -/
theorem positive_iff (x : Peel) (i : Topology) : 0 < x.weight i ↔ x.Positive i := by
  induction x with
  | tree j path =>
    rw [weight, Positive]
    by_cases hj : j = i
    · simp [hj, sub_pos, Real.exp_lt_one_iff]
    · simp [hj]
  | split p hp hp' l r hl hr =>
    rw [weight, Positive, ← hl, ← hr]
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hn.1)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp'.le) hn.2))) h
    · rintro (h | h)
      · exact add_pos_of_pos_of_nonneg (mul_pos hp h)
          (mul_nonneg (sub_nonneg.mpr hp'.le) (r.weight_nonneg i))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (l.weight_nonneg i))
          (mul_pos (sub_pos.mpr hp') h)
  | cycle _ _ => simp [weight, Positive]

/-- `lem:peel` A cycle-free reduction separates the uniform and resolved masses. -/
theorem decomposition (x : Peel) (h : ¬x.HasCycle) :
    0 < x.survival ∧ x.survival + ∑ i, x.weight i = 1 ∧
    ∀ i, x.cf i = x.survival / 3 + x.weight i := by
  induction x with
  | tree i path =>
    refine ⟨Real.exp_pos _, ?_, fun _ => rfl⟩
    simp [weight, survival]
  | split p hp hp' l r hl hr =>
    obtain ⟨sl, tl, fl⟩ := hl (fun h' => h (Or.inl h'))
    obtain ⟨sr, tr, fr⟩ := hr (fun h' => h (Or.inr h'))
    refine ⟨add_pos (mul_pos hp sl) (mul_pos (sub_pos.mpr hp') sr), ?_, ?_⟩
    · simp only [survival, weight, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination p * tl + (1 - p) * tr
    · intro i
      rw [cf, survival, weight, fl, fr]
      ring
  | cycle _ _ => exact False.elim (h trivial)

/-- `lem:peel` A missing topology is minimal, with strict comparison exactly at positive occurrences. -/
theorem missing_minimal (x : Peel) (h : ¬x.HasCycle) (i j : Topology) (hj : ¬x.Displays j) :
    x.cf j ≤ x.cf i ∧ (x.cf j < x.cf i ↔ x.Positive i) := by
  have hw : x.weight j = 0 := by
    exact le_antisymm (not_lt.mp (fun h' => hj (positive_displayed ((x.positive_iff j).mp h'))))
      (x.weight_nonneg j)
  rw [(x.decomposition h).2.2 j, (x.decomposition h).2.2 i, hw, ← x.positive_iff]
  exact ⟨add_le_add_right (x.weight_nonneg i) _, add_lt_add_iff_left _⟩

theorem anomaly_requires_cycle (x : Peel) (h : x.Anomalous) : x.HasCycle := by
  obtain ⟨i, j, _, hj, hq⟩ := h
  by_contra hn
  exact (not_lt.mpr (x.missing_minimal hn i j hj).1) hq

end Peel

namespace Reductions

variable {A : Type*} (r : Reductions A)

theorem realize (hr : r.TreeHybridRules) (a : A) :
    ∃ x : Peel, r.displays a = x.Displays ∧ r.score a = x.cf ∧ (x.HasCycle → r.containsCycle a) := by
  induction a using WellFounded.induction (measure r.rank).wf with
  | h a ih =>
    rcases hr a with hw | ⟨i, path, hd, hf⟩ | ⟨p, b, c, hp, hp', hb, hc, hd, hf, hs⟩
    · exact ⟨.cycle (r.displays a) (r.score a), rfl, rfl, fun _ => hw⟩
    · exact ⟨.tree i path, hd, hf, fun h => False.elim h⟩
    · obtain ⟨l, dl, fl, cl⟩ := ih b hb
      obtain ⟨m, dm, fm, cm⟩ := ih c hc
      refine ⟨.split p hp hp' l m, ?_, ?_, fun h => hs (Or.imp cl cm h)⟩
      · funext i
        rw [Peel.Displays, ← dl, ← dm]
        exact propext (hd i)
      · funext i
        rw [Peel.cf, ← fl, ← fm]
        exact hf i

/-- `thm:cycle` Under the tree and hybrid reduction rules a hard anomaly forces a cycle. -/
theorem anomaly_requires_cycle (hr : r.TreeHybridRules) (a : A) (i j : Topology) (hi : r.displays a i) (hj : ¬r.displays a j)
    (hq : r.score a i < r.score a j) : r.containsCycle a := by
  obtain ⟨x, hd, hf, hc⟩ := r.realize hr a
  rw [hd] at hi hj
  rw [hf] at hq
  exact hc (x.anomaly_requires_cycle ⟨i, j, hi, hj, hq⟩)

end Reductions

end RootBlob.Process
