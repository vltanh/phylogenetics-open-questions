module

public import PairwiseBlob.GenericDefs

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

private abbrev Cases (N : Model α V) :=
  {s : Arcs V × Arcs V × Arcs V × Arcs V // Intrusion N s.1 s.2.1 s.2.2.1 s.2.2.2}

private def val (l : Lengths V) (i : Cases N) :=
  contrast l i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2

private theorem cases_iff {δ : ℝ} : Gap N l δ ↔ ∀ i : Cases N, δ < |val l i| :=
  ⟨fun h i => h _ _ _ _ i.property, fun h E F U W hi => h ⟨(E,F,U,W), hi⟩⟩

variable [Fintype V]

theorem Gap.margin (h : Gap N l 0) : ∃ δ > 0, Gap N l δ := by
  classical
  by_cases he : (univ : Finset (Cases N)).Nonempty
  · obtain ⟨i, _, hi⟩ := exists_min_image _ (fun i => |val l i|) he
    have hp := cases_iff.mp h i
    exact ⟨|val l i|/2, half_pos hp, cases_iff.mpr
      (fun j => (half_lt_self hp).trans_le (hi j (mem_univ _)))⟩
  exact ⟨1, one_pos, cases_iff.mpr fun i => (he ⟨i, mem_univ _⟩).elim⟩

variable {ι : Type} [Fintype ι]

theorem gap_generic_affine (N : Model α V) (L : (ι → ℝ) → Lengths V) (hc : Continuous L)
    (ha : ∀ x y (r : ℝ), L ((1-r) • x + r • y) = (1-r) • L x + r • L y)
    (hd : ∀ E F U W, Intrusion N E F U W → ∃ x, contrast (L x) E F U W ≠ 0) :
    IsOpen {x | Gap N (L x) 0} ∧ Dense {x | Gap N (L x) 0} := by
  classical
  let Z (i : Cases N) := {x | val (L x) i ≠ 0}
  have he : {x | Gap N (L x) 0} = ⋂ i, Z i := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Z, cases_iff, abs_pos]
  have ho (i) : IsOpen (Z i) := by
    have h (S : Arcs V) : Continuous (fun x => total (L x) S) :=
      continuous_finsetSum _ fun j _ => (continuous_apply j).comp hc
    exact isOpen_ne_fun (((h _).add (h _)).sub ((h _).add (h _))) continuous_const
  rw [he]
  refine ⟨isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho ?_⟩
  intro i
  obtain ⟨y, hy⟩ := hd _ _ _ _ i.property
  change val (L y) i ≠ 0 at hy
  refine dense_iff_inter_open.mpr ?_
  rintro O hopen ⟨x, hx⟩
  by_cases hn : val (L x) i = 0
  · let f (r : ℝ) := (1-r) • x + r • y
    have hf : Continuous f := by unfold f; fun_prop
    have hz : (0 : ℝ) ∈ f ⁻¹' O := by simpa [f] using hx
    obtain ⟨r, hr, hr'⟩ := (dense_compl_singleton (0 : ℝ)).inter_open_nonempty
      _ (hopen.preimage hf) ⟨_, hz⟩
    have hs (S : Arcs V) :
        total (L (f r)) S = (1-r) * total (L x) S + r * total (L y) S := by
      simp [total, f, ha, sum_add_distrib, mul_sum]
    have hh : val (L (f r)) i = (1-r) * val (L x) i + r * val (L y) i := by
      unfold val contrast
      rw [hs, hs, hs, hs]
      ring
    refine ⟨f r, hr, show val (L (f r)) i ≠ 0 from ?_⟩
    rw [hh, hn, mul_zero, zero_add]
    exact mul_ne_zero hr' hy
  exact ⟨x, hx, hn⟩

theorem gap_generic_internal (N : Model α V) (base : Lengths V) :
    IsOpen {x | Gap N (N.assign base x) 0} ∧ Dense {x | Gap N (N.assign base x) 0} := by
  classical
  apply gap_generic_affine
  · refine continuous_pi fun e => ?_
    by_cases he : N.Internal e
    · simp only [Model.assign, ite_eq_left he]
      exact continuous_apply _
    simp only [Model.assign, ite_eq_right he]
    exact continuous_const
  · intro x y r
    ext e
    by_cases he : N.Internal e <;> simp [Model.assign, he]
    ring
  intro E F U W
  rintro ⟨e, hi, hm, hn⟩
  let f : Lengths V := fun j => if e = j then 1 else 0
  have he : ∀ j, N.assign base f j = N.assign base 0 j + f j := by
    intro j
    by_cases hj : j = e
    · subst j; simp [Model.assign, hi]
    simp [Model.assign, f, Ne.symm hj]
  have hs (S : Arcs V) : total (N.assign base f) S =
      total (N.assign base 0) S + if e ∈ S then 1 else 0 := by
    unfold total
    simp_rw [he, sum_add_distrib]
    simp [f]
  by_cases hz : contrast (N.assign base 0) E F U W = 0
  · refine ⟨f, ?_⟩
    unfold contrast at *
    rw [hs, hs, hs, hs, ite_eq_right (fun h => hn (mem_union_left _ h)),
      ite_eq_right (fun h => hn (mem_union_right _ h))]
    rcases mem_union.mp hm with h | h
    · rw [ite_eq_left h]; split <;> linarith
    rw [ite_eq_left h]; split <;> linarith
  exact ⟨0, hz⟩

end PairwiseBlob.Network
