module

public import ThresholdCutoff.Cliques

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


/-- A joint certificate for weighted cuts, sparse recovery and clique completion. -/
theorem joint_recovery {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    (s : E → X → Bool) (w : E → ℚ) (d : Distance X)
    (f : X → Fin 4) (k : E) (depth δ : ℚ)
    (ha : Around s f k) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i) (hδ : 0 ≤ δ) (hh : Heavy s w δ)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e)
    (hcert : Certificate (cutDist s w) (cutDist s w) depth)
    (hg : goodShort d (cutDist s w) (depth + 3*δ) δ) :
    let D := cutDist s w
    ∃ q c t, firstAt d (Success d) q ∧ firstAt d (Certificate D d) c ∧
      firstAt d (MayFit d (cutPath s) q) t ∧
      depth - δ ≤ q ∧ q ≤ c ∧ c ≤ depth + δ ∧ t ≤ q + 2*δ ∧
      Complete (Input d q) ∧ ¬ Conflict (Input d q) ∧ Deduce (Input d q) = Display D ∧
      (∀ a b x e, Display D a b x e → width d a b x e ≤ c →
        width D a b x e ≤ depth + 2*δ) ∧
      (∀ u r, feasibleCompletion d (cutPath s) q t r u →
        HasElimination (cutDist s u) r ∧ Determines D (MaxClique (cutDist s u) r) ∧
        ∀ S, Clique (cutDist s u) r S → Clique D (depth + 4*δ) S) := by
  intro D
  have hn : goodShort d D (depth + δ) δ :=
    fun x y hxy he => hg x y hxy (he.trans (by linarith))
  obtain ⟨hu,hv⟩ := compatible_metric s w hs hw
  have hm := binary_margin s w δ hs hb hw hh
  have hed := edge_barrier s w f k depth ha hs hw hl
  obtain ⟨q,c,hq,hc,hlo,hqc,hhi,hcom,hclean,he⟩ :=
    noisy_recovery d D depth δ f hu hv hed hcert hδ hm hn
  have hqu := hqc.trans hhi
  obtain ⟨t,ht,htq,hfeas⟩ := least_completion d (cutPath s) w depth δ q
    (fun _ hp => compatible_metric _ _ hs hp) hw hδ hg hqu hq.1
  refine ⟨q,c,t,hq,hc,ht,hlo,hqc,hhi,htq,hcom,hclean,he,?_,?_⟩
  · intro a b x e hd hr
    exact (width_push hd.1 hr (edge_push hn hhi)).trans (by linarith)
  · intro u r hf
    obtain ⟨hel,hi,_,hd⟩ := hfeas _ _ hf
    have hs' : SymmDist (cutDist s u) := cut_symm s u
    refine ⟨hel,completion_determines D d _ q r hu hv hs'
      (input_sound hδ hm hn hqu) hcom hi,?_⟩
    intro S hS x hx y hy hxy
    exact (hd _ _ ⟨hxy,hS _ hx _ hy hxy⟩).2

end ThresholdCutoffProof
