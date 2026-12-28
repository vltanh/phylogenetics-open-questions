module

public import ThresholdCutoff.Recovery
public import ThresholdCutoff.Exchange
public import ThresholdCutoff.Graph

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


theorem covered_width {q : ℚ} {P : Finset X → Prop} (hp : ∀ S, P S → Clique D q S)
    (h : Covered P a b c e) (he : Distinct a b c e) : width D a b c e ≤ q := by
  obtain ⟨S,hs,ha,hb,hc,he'⟩ := h
  have h := hp S hs
  exact width_le.mpr ⟨h _ ha _ hb he.1,h _ ha _ hc he.2.1,h _ ha _ he' he.2.2.1,
    h _ hb _ hc he.2.2.2.1,h _ hb _ he' he.2.2.2.2.1,h _ hc _ he' he.2.2.2.2.2⟩

variable [Fintype X] [DecidableEq X]

theorem width_covered {q : ℚ} (hs : SymmDist D) (h : width D a b c e ≤ q) :
    Covered (MaxClique D q) a b c e := by
  classical
  let S : Finset X := {a,b,c,e}
  have hs' : Clique D q S := by
    intro x hx y hy hn
    simp only [S,mem_insert,mem_singleton] at hx hy
    have hw := width_le.mp h
    have g := hs x y
    grind
  let C := univ.filter fun U => S ⊆ U ∧ Clique D q U
  obtain ⟨U,hu,hm⟩ := C.exists_max_image card
    ⟨S,mem_filter.mpr ⟨mem_univ _,Subset.refl _,hs'⟩⟩
  obtain ⟨hsub,hcl⟩ := (mem_filter.mp hu).2
  refine ⟨U,⟨hcl,?_⟩,hsub (by simp [S]),hsub (by simp [S]),hsub (by simp [S]),
    hsub (by simp [S])⟩
  intro V hv hv'
  have hn := hm V (mem_filter.mpr ⟨mem_univ _,hsub.trans hv,hv'⟩)
  exact (eq_of_subset_of_card_le hv hn).symm.subset

omit [Fintype X] [DecidableEq X] in
theorem deduced_determines (P : Finset X → Prop)
    (hs : SymmDist D) (ht : TreeIneq D) (hd : Sound D Q) (hc : Complete Q)
    (hp : ∀ a b c e, Q a b c e → Covered P a b c e) : Determines D P := by
  intro F hf hf' h
  have ha : Sound F Q := fun _ _ _ _ he => h _ _ _ _ (hd _ _ _ _ he) (hp _ _ _ _ he)
  exact (closure_exact hs (closure_sound _ _ hs ht hd) hc).symm.trans
    (closure_exact hf (closure_sound _ _ hf hf' ha) hc)

/-- Every symmetric supergraph of a complete, correct input graph determines the topology. -/
theorem completion_determines {X : Type} [Fintype X] [DecidableEq X]
    (D d u : Distance X) (q r : ℚ)
    (hs : SymmDist D) (ht : TreeIneq D) (hu : SymmDist u) (hd : Sound D (Input d q))
    (hc : Complete (Input d q))
    (hi : ∀ x y, thresholdEdge d q x y → thresholdEdge u r x y) :
    Determines D (MaxClique u r) := by
  exact deduced_determines _ hs ht hd hc
    (fun _ _ _ _ h => width_covered hu (width_push h.1 h.2.1 hi))

omit [Fintype X] [DecidableEq X] in
/-- Every determining family must pay the extremal witness diameter. -/
theorem family_lower {X E : Type} [Fintype E] [DecidableEq E]
    (s : E → X → Bool) (w : E → ℚ) (f : X → Fin 4) (k : E) (depth q : ℚ)
    (ha : Around s f k) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e)
    (P : Finset X → Prop) (hp : ∀ S, P S → Clique (cutDist s w) q S)
    (hd : Determines (cutDist s w) P) : depth ≤ q := by
  obtain ⟨hs',_,hk,a,b,c,e,ht,hf⟩ := nni_witness s w f k depth ha hs hb hw hl
  obtain ⟨hu,hf'⟩ := compatible_metric _ _ hs' hw
  apply le_of_not_gt
  intro hn
  have he := hd _ hu hf' (fun _ _ _ _ ht' hc => hk _ _ _ _ ht'
      ((covered_width hp hc ht'.1).trans_lt hn))
  rw [he] at ht
  exact lt_asymm (lt_min_iff.mp ht.2).1 (lt_min_iff.mp hf.2).1

/-- Exact characterization of the maximal-clique cutoff and the minimum diameter. -/
theorem maximal_cutoff {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (s : E → X → Bool) (w : E → ℚ) (f : X → Fin 4) (k : E) (depth q : ℚ)
    (ha : Around s f k) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e)
    (hcert : Certificate (cutDist s w) (cutDist s w) depth) :
    Determines (cutDist s w) (MaxClique (cutDist s w) q) ↔ depth ≤ q := by
  constructor
  · exact family_lower s w f k depth q ha hs hb hw hl _ (fun _ h => h.1)
  intro hq
  obtain ⟨hu,hv⟩ := compatible_metric s w hs hw
  have hd : Sound (cutDist s w)
      (fun a b c e => Display (cutDist s w) a b c e ∧ width (cutDist s w) a b c e ≤ depth) :=
    fun _ _ _ _ h => h.1
  have hc := (cherry_recovery _ _ hu hv hd hcert).1
  exact deduced_determines _ hu hv hd hc
    (fun _ _ _ _ h => width_covered hu (h.2.trans hq))

end ThresholdCutoffProof
