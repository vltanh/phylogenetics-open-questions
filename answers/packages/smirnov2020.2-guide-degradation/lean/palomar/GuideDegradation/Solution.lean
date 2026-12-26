module
public import GuideDegradation.Main

@[expose] public section
namespace GuideDegradationChallenge
open GuideDegradation Finset

section
variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {a : α} {E : Finset (Finset α)} {e f c d : Finset α}

theorem rootSides_sdiff (hG : GoodEdges U a E) (he : e ∈ E) (hf : f ∈ E) :
    rootSides U E e \ rootSides U E f =
      (ancestors E f \ ancestors E e) ∪
      (negative E e \ negative E f).image (fun c => U \ c) := by
  exact GuideDegradation.rootSides_sdiff hG he hf

end

section
variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {a : α} {E : Finset (Finset α)} {e f c d : Finset α}

theorem edgeLoss_formula (he : e ∈ E) (hf : f ∈ E) :
    edgeLoss E e f =
      (ancestors E e \ ancestors E f).card +
      (ancestors E f \ ancestors E e).card +
      (if e ⊆ f ∨ f ⊆ e then 0 else 1) := by
  exact GuideDegradation.edgeLoss_formula he hf

end

section
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

theorem attachment_distance (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (he : e ∈ E) (he' : e' ∈ E) (hf : f ∈ F) (hf' : f' ∈ F) :
    loss (merge U V E F e' f') (merge U V E F e f) =
      edgeLoss E e e' + edgeLoss F f f' := by
  exact GuideDegradation.attachment_distance hE hF he he' hf hf'

end

section
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

theorem merger_diameter (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (hne : E.Nonempty) (hnf : F.Nonempty) :
    IsGreatest {d : ℕ | ∃ e ∈ E, ∃ e' ∈ E, ∃ f ∈ F, ∃ f' ∈ F,
      loss (merge U V E F e' f') (merge U V E F e f) = d}
      (edgeDiameter E + edgeDiameter F) := by
  exact GuideDegradation.merger_diameter hE hF hne hnf

end

section
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

theorem merge_restrict_left (hE : GoodEdges U a E) (he : e ∈ E) :
    restrictLeft U a (merge U V E F e f) = E := by
  exact GuideDegradation.merge_restrict_left hE he

end

section
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

theorem merge_restrict_right (hF : GoodEdges V b F) (hf : f ∈ F) :
    restrictRight V b (merge U V E F e f) = F := by
  exact GuideDegradation.merge_restrict_right hF hf

end

section
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

theorem candidates_card (hE : GoodEdges U a E) (hF : GoodEdges V b F) :
    (candidates U V E F).card = E.card * F.card := by
  exact GuideDegradation.candidates_card hE hF

end

section
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

theorem binary_degradation_bound (hE : Hierarchy U a E) (hF : Hierarchy V b F)
    (ha : 3 ≤ U.card) (hb : 3 ≤ V.card)
    (hEc : E.card = 2*U.card-3) (hFc : F.card = 2*V.card-3)
    (he : e ∈ E) (he' : e' ∈ E) (hf : f ∈ F) (hf' : f' ∈ F) :
    loss (merge U V E F e' f') (merge U V E F e f) ≤ U.card + V.card - 4 := by
  exact GuideDegradation.binary_degradation_bound hE hF ha hb hEc hFc he he' hf hf'

end

section
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

theorem merge_centroid (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (he : e ∈ E) (hf : f ∈ F) {k : ℕ} (hUk : U.card = k) (hVk : V.card = k)
    (s : Split α β) : Centroid k (merge U V E F e f) s ↔ s = none := by
  exact GuideDegradation.merge_centroid hE hF he hf hUk hVk s

end

section


theorem catEdges_hierarchy {m : ℕ} (hm : 1 ≤ m) :
    Hierarchy (catTaxa m) 0 (catEdges m) := by
  exact GuideDegradation.catEdges_hierarchy hm

end

section


theorem catEdges_card (m : ℕ) : (catEdges m).card = 2*m+1 := by
  exact GuideDegradation.catEdges_card m

end

section


theorem caterpillar_distance {m : ℕ} (hm : 1 ≤ m) :
    edgeLoss (catEdges m) (catNear m) (catFar m) = m := by
  exact GuideDegradation.caterpillar_distance hm

end

section


theorem sharp_degradation {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    loss
      (merge (catTaxa m) (catTaxa r) (catEdges m) (catEdges r) (catFar m) (catFar r))
      (merge (catTaxa m) (catTaxa r) (catEdges m) (catEdges r) (catNear m) (catNear r))
      = m+r := by
  exact GuideDegradation.sharp_degradation hm hr

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}

theorem centroid_step_singleton (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    {k : ℕ} (hUk : U.card = k) (hVk : V.card = k)
    {G T : Finset (Split α β)} (hG : G ∈ candidates U V E F)
    (hT : T ∈ candidates U V E F) :
    stepOutputs k (candidates U V E F) G T = {G} := by
  exact GuideDegradation.centroid_step_singleton hE hF hUk hVk hG hT

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}

theorem persistent_fixed_guide (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    {k : ℕ} (hUk : U.card = k) (hVk : V.card = k)
    {G : Finset (Split α β)} (hG : G ∈ candidates U V E F)
    (T : ℕ → Finset (Split α β)) (h0 : T 0 ∈ candidates U V E F)
    (hstep : ∀ n, T (n+1) ∈ stepOutputs k (candidates U V E F) G (T n)) :
    ∀ n, T (n+1) = G := by
  exact GuideDegradation.persistent_fixed_guide hE hF hUk hVk hG T h0 hstep

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}

theorem caterpillar_iterations {m : ℕ} (hm : 1 ≤ m)
    (T : ℕ → Finset (Split ℕ ℕ))
    (h0 : T 0 = merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m)
      (catNear m) (catNear m))
    (hstep : ∀ n, T (n+1) ∈ stepOutputs (m+2)
      (candidates (catTaxa m) (catTaxa m) (catEdges m) (catEdges m))
      (merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) (catFar m) (catFar m))
      (T n)) :
    ∀ n, loss (T (n+1)) (T 0) = 2*m := by
  exact GuideDegradation.caterpillar_iterations hm T h0 hstep

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}

theorem extremalSequence_valid {m : ℕ} (hm : 1 ≤ m) :
    (∀ n, extremalSequence m (n+1) ∈ stepOutputs (m+2)
      (candidates (catTaxa m) (catTaxa m) (catEdges m) (catEdges m))
      (merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) (catFar m) (catFar m))
      (extremalSequence m n)) ∧
    (∀ n, loss (extremalSequence m (n+1)) (extremalSequence m 0) = 2*m) := by
  exact GuideDegradation.extremalSequence_valid hm

end

section


theorem segment_size (k : ℕ) (p : BlockOrder) (a b : ℕ) (hb : b ≤ 4*k) :
    (segment k p a b).card = b - a := by
  exact GuideDegradation.segment_size k p a b hb

end

section


theorem spine_size (k : ℕ) (hk : 3 ≤ k) (p : BlockOrder) :
    (spine k p).card = 4*k-3 := by
  exact GuideDegradation.spine_size k hk p

end

section


theorem segment_is_block (k : ℕ) (p : BlockOrder) (b : Fin 4) :
    segment k p (k*(p b).val) (k*((p b).val+1)) = univ.filter fun x => x.1 = b := by
  exact GuideDegradation.segment_is_block k p b

end

section


theorem forced_centroids (k : ℕ) (hk : 3 ≤ k) (p : BlockOrder) :
    fourDecomposition k (spine k p) := by
  exact GuideDegradation.forced_centroids k hk p

end

section


theorem block_traces (k : ℕ) (p : BlockOrder) (b : Fin 4) :
    traces k p b = (Icc 0 k).image fun t => (univ : Finset (Fin k)).filter fun i => i.val < t := by
  exact GuideDegradation.block_traces k p b

end

section


theorem no_blending (k : ℕ) (p : BlockOrder) (s : Finset (BlockLeaf k)) (hs : s ∈ spine k p)
    (b c : Fin 4) (hb : splitsBlock k s b) (hc : splitsBlock k s c) : b = c := by
  exact GuideDegradation.no_blending k p s hs b c hb hc

end

section


theorem no_shared_split (k : ℕ) (hk : 3 ≤ k) :
    Disjoint (spine k 1) (spine k crossed) := by
  exact GuideDegradation.no_shared_split k hk

end

section


theorem full_loss (k : ℕ) (hk : 3 ≤ k) :
    loss (spine k crossed) (spine k 1) = 4*k-3 ∧
    loss (spine k 1) (spine k crossed) = 4*k-3 := by
  exact GuideDegradation.full_loss k hk

end

section


theorem guide_selected (k : ℕ) (hk : 3 ≤ k) (C : Finset (BlockTree k))
    (hC : mergerFamily k C) (R : BlockTree k) :
    Optimal C (spine k crossed) R ↔ R = spine k crossed := by
  exact GuideDegradation.guide_selected k hk C hC R

end

section


theorem block_run_valid (k : ℕ) (hk : 3 ≤ k) (i : ℕ) :
    blockStep k (blockRun k i) (blockRun k (i+1)) := by
  exact GuideDegradation.block_run_valid k hk i

end

section


theorem complete_degradation (k : ℕ) (hk : 3 ≤ k) (T : ℕ → BlockTree k)
    (h0 : T 0 = spine k 1) (hstep : ∀ i, blockStep k (T i) (T (i+1))) (i : ℕ) :
    T (i+1) = spine k crossed ∧ loss (T (i+1)) (T 0) = 4*k-3 ∧
      loss (T 0) (T (i+1)) = 4*k-3 := by
  exact GuideDegradation.complete_degradation k hk T h0 hstep i

end

end GuideDegradationChallenge
