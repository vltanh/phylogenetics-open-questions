module

public import ThresholdCutoff.Cherry
public import ThresholdCutoff.Barrier
public import ThresholdCutoff.Perturb

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


theorem success_mono {q t : ℚ} (hle : q ≤ t) (h : Success d q) : Success d t := by
  have hp (x y) (he : thresholdEdge d q x y) : thresholdEdge d t x y :=
    ⟨he.1,he.2.trans hle⟩
  rcases h with hc|hc
  · exact .inl (complete_mono (fun _ _ _ _ => input_push hp) hc)
  obtain ⟨w,x,y,z,hc,hc'⟩ := hc
  exact .inr ⟨w,x,y,z,closure_mono (fun _ _ _ _ => input_push hp) hc,
    closure_mono (fun _ _ _ _ => input_push hp) hc'⟩

variable [Fintype X] [DecidableEq X]

theorem certificate_edge {q : ℚ} (hn : 4 ≤ Fintype.card X) (hc : Certificate D d q) :
    ∃ x y, thresholdEdge d q x y := by
  have aux {S : Finset X}
      (h : Cherry D (fun a b c e => Display D a b c e ∧ width d a b c e ≤ q) S)
      (hs : 4 ≤ S.card) : ∃ x y, thresholdEdge d q x y := by
    cases h with
    | base h => omega
    | step _ _ _ _ _ h _ => exact ⟨_,_,h.1.1.1,(width_le.mp h.2).1⟩
  exact aux hc (by simpa)

theorem certificate_first {q : ℚ} (hn : 4 ≤ Fintype.card X) (hc : Certificate D d q) :
    ∃ t, firstAt d (Certificate D d) t ∧ t ≤ q := by
  obtain ⟨r,hw,hr,hg⟩ := round_down d q (certificate_edge hn hc)
  have hcert : Certificate D d r :=
    cherry_mono (fun _ _ _ _ h => ⟨h.1,width_push h.1.1 h.2 hg⟩) hc
  obtain ⟨t,ht⟩ := first_exists d (Certificate D d) r hw hcert
  obtain ⟨x,y,hxy,rfl⟩ := hw
  exact ⟨t,ht,(ht.2.2 _ _ hxy hcert).trans hr⟩

/-- The optimal observed cherry certificate has a true diameter bound. -/
theorem sparse_optimum {X : Type} [Fintype X] [DecidableEq X]
    (d D : Distance X) (depth δ : ℚ)
    (hn : 4 ≤ Fintype.card X) (hs : SymmDist D) (ht : TreeIneq D)
    (hδ : 0 ≤ δ) (hg : goodShort d D (depth + δ) δ)
    (hc : Certificate D D depth) :
    ∃ t, firstAt d (Certificate D d) t ∧ t ≤ depth + δ ∧
      (∀ a b c e, Display D a b c e → width d a b c e ≤ t →
        width D a b c e ≤ depth + 2*δ) ∧
      Deduce (fun a b c e => Display D a b c e ∧ width d a b c e ≤ t) = Display D := by
  have hor : Certificate D d (depth + δ) :=
    cherry_mono (fun _ _ _ _ h => ⟨h.1,width_push h.1.1 h.2
      (edge_push (short_reverse hg) (by linarith))⟩) hc
  obtain ⟨t,hw,hu⟩ := certificate_first hn hor
  refine ⟨t,hw,hu,?_,(cherry_recovery D _ hs ht (fun _ _ _ _ h => h.1) hw.2.1).2.2⟩
  intro a b c e he h
  exact (width_push he.1 h (edge_push hg hu)).trans (by linarith)

/-- Theorem 2. Complete first closure and the optimal sparse cutoff under local noise. -/
theorem noisy_recovery {X : Type} [Fintype X] [DecidableEq X]
    (d D : Distance X) (depth δ : ℚ) (f : X → Fin 4)
    (hs : SymmDist D) (ht : TreeIneq D) (hb : Barrier D depth f)
    (hc : Certificate D D depth) (hδ : 0 ≤ δ) (hm : Margin D δ)
    (hg : goodShort d D (depth + δ) δ) :
    ∃ q t, firstAt d (Success d) q ∧ firstAt d (Certificate D d) t ∧
      depth - δ ≤ q ∧ q ≤ t ∧ t ≤ depth + δ ∧
      Complete (Input d q) ∧ ¬ Conflict (Input d q) ∧ Deduce (Input d q) = Display D := by
  have hn : 4 ≤ Fintype.card X := by simpa using Fintype.card_le_of_surjective f hb.onto
  obtain ⟨t,hw,hu,_,_⟩ := sparse_optimum d D depth δ hn hs ht hδ hg hc
  have hch : Cherry D (Input d t) univ := by
    apply cherry_mono _ hw.2.1
    intro a b c e he
    exact ⟨he.1.1,he.2,(noisy_equiv hδ hm hg hu he.1.1 he.2).mpr he.1⟩
  have hgood := (cherry_recovery D _ hs ht (input_sound hδ hm hg hu) hch).1
  obtain ⟨q,hq⟩ := first_exists d (Success d) t hw.1 (.inl hgood)
  have clean (r : ℚ) (hr : r ≤ t) : ¬ Conflict (Input d r) :=
    no_conflict (closure_sound D _ hs ht (input_sound hδ hm hg (hr.trans hu)))
  have early (r : ℚ) (hr : r < depth - δ) : ¬ Complete (Input d r) := by
    have hr' : r ≤ depth + δ := by linarith
    apply short_incomplete D _ depth f hb hs ht (input_sound hδ hm hg hr')
    intro a b c e he
    exact lt_of_le_of_lt (width_push he.1 he.2.1 (edge_push hg hr')) (by linarith)
  obtain ⟨hcom,hcl,hl,hqu⟩ := first_successful_cutoff d depth δ q t
    (fun r => Complete (Input d r)) (fun r => Conflict (Input d r)) hq hw.1
    ⟨hu,hgood⟩ clean early
  have hqt : q ≤ t := by
    obtain ⟨x,y,hxy,rfl⟩ := hw.1
    exact hq.2.2 _ _ hxy (.inl hgood)
  exact ⟨q,t,hq,hw,hl,hqt,hu,hcom,hcl,
    closure_exact hs (closure_sound D _ hs ht (input_sound hδ hm hg hqu)) hcom⟩

/-- Theorem 1. The successful widths for the exact metric start at the barrier. -/
theorem exact_closure {X : Type} [Fintype X] [DecidableEq X]
    (D : Distance X) (depth q : ℚ) (f : X → Fin 4)
    (hs : SymmDist D) (ht : TreeIneq D) (hb : Barrier D depth f)
    (hc : Certificate D D depth) (hm : Margin D 0) :
    Complete (Input D q) ↔ depth ≤ q := by
  have hg : goodShort D D (q+0) 0 := fun _ _ _ _ => by simp
  have hu : q ≤ q+0 := by simp
  have h := input_sound le_rfl hm hg hu
  constructor
  · intro hcom
    exact le_of_not_gt fun hn =>
      short_incomplete D _ depth f hb hs ht h (fun _ _ _ _ he => lt_of_le_of_lt he.2.1 hn) hcom
  intro hq
  apply (cherry_recovery D _ hs ht h _).1
  apply cherry_mono _ hc
  intro a b c e he
  have hw := he.2.trans hq
  exact ⟨he.1.1,hw,(noisy_equiv le_rfl hm hg hu he.1.1 hw).mpr he.1⟩

end ThresholdCutoffProof
