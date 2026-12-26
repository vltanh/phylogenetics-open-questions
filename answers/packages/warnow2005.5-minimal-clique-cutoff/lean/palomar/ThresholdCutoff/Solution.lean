module

public import ThresholdCutoff.Main

@[expose] public section

open ThresholdCutoff

namespace ThresholdCutoffChallenge

theorem exact_cutoff {X : Type} (D : Distance X) (depth q : ℚ)
    (treeQuartet : Quartet X → Prop) (representative : Quartet X → Prop)
    (determines : (Quartet X → Prop) → Prop)
    (hmon : ∀ A B, (∀ s, A s → B s) → determines A → determines B)
    (hrep : determines representative)
    (hwidth : ∀ s, representative s → treeQuartet s ∧ quartetWidth D s ≤ depth)
    (hnni : q < depth → ¬ determines (fun s => treeQuartet s ∧ quartetWidth D s ≤ q)) :
    determines (fun s => treeQuartet s ∧ quartetWidth D s ≤ q) ↔ depth ≤ q :=
  ThresholdCutoffProof.exact_cutoff D depth q treeQuartet representative determines hmon hrep hwidth hnni

theorem four_point_stability (δ ab ce ac be ae bc ab' ce' ac' be' ae' bc' : ℚ)
    (herrors : |ab' - ab| ≤ δ ∧ |ce' - ce| ≤ δ ∧ |ac' - ac| ≤ δ ∧
      |be' - be| ≤ δ ∧ |ae' - ae| ≤ δ ∧ |bc' - bc| ≤ δ)
    (hgap : ab + ce + 4 * δ < min (ac + be) (ae + bc)) :
    ab' + ce' < min (ac' + be') (ae' + bc') :=
  ThresholdCutoffProof.four_point_stability δ ab ce ac be ae bc ab' ce' ac' be' ae' bc' herrors hgap

theorem first_successful_cutoff {X : Type} [Fintype X] (d : Distance X) (depth δ q q₀ : ℚ)
    (complete conflicts : ℚ → Prop)
    (hfirst : firstAt d (fun q => complete q ∨ conflicts q) q)
    (hwidth : ∃ x y, x ≠ y ∧ q₀ = d x y)
    (hgood : q₀ ≤ depth + δ ∧ complete q₀)
    (hclean : ∀ q' ≤ q₀, ¬ conflicts q')
    (hinsufficient : ∀ q' < depth - δ, ¬ complete q') :
    complete q ∧ ¬ conflicts q ∧ depth - δ ≤ q ∧ q ≤ depth + δ :=
  ThresholdCutoffProof.first_successful_cutoff d depth δ q q₀ complete conflicts hfirst hwidth hgood hclean hinsufficient

theorem oracle_graph_sandwich {X : Type} (d D : Distance X) (depth δ q : ℚ)
    (hδ : 0 ≤ δ) (hq : q ≤ depth + δ) (hgood : goodShort d D (depth + 3 * δ) δ) :
    (∀ x y, thresholdEdge d q x y → thresholdEdge D (q + δ) x y) ∧
    ∀ x y, thresholdEdge D (q + δ) x y → thresholdEdge d (q + 2 * δ) x y :=
  ThresholdCutoffProof.oracle_graph_sandwich d D depth δ q hδ hq hgood

theorem normalize_completion {X E : Type} [Fintype X] [Fintype E] (d : Distance X)
    (path : X → X → Finset E) (u : E → ℚ) (q t r : ℚ)
    (hpos : ∀ e, 0 < u e)
    (hinclude : ∀ x y, thresholdEdge d q x y → pathDistance path u x y ≤ r)
    (hexclude : ∀ x y, x ≠ y → t < d x y → r < pathDistance path u x y) :
    ∃ u' r', feasibleCompletion d path q t r' u' :=
  ThresholdCutoffProof.normalize_completion d path u q t r hpos hinclude hexclude

theorem completion_sandwich {X E : Type} (d : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (q t r : ℚ) (hf : feasibleCompletion d path q t r u) :
    (∀ x y, thresholdEdge d q x y → thresholdEdge (pathDistance path u) r x y) ∧
    ∀ x y, thresholdEdge (pathDistance path u) r x y → thresholdEdge d t x y :=
  ThresholdCutoffProof.completion_sandwich d path u q t r hf

theorem completion_diameter {X E : Type} (d D : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (depth δ q t r : ℚ)
    (hgood : goodShort d D (depth + 3 * δ) δ)
    (hf : feasibleCompletion d path q t r u)
    (hq : q ≤ depth + δ) (ht : t ≤ q + 2 * δ) :
    ∀ x y, thresholdEdge (pathDistance path u) r x y →
      thresholdEdge D (depth + 4 * δ) x y :=
  ThresholdCutoffProof.completion_diameter d D path u depth δ q t r hgood hf hq ht

theorem compatible_metric {X E : Type} [Fintype E] (s : E → X → Bool) (w : E → ℚ)
    (hs : Compatible s) (hw : ∀ i, 0 < w i) :
    SymmDist (cutDist s w) ∧ TreeIneq (cutDist s w) :=
  ThresholdCutoffProof.compatible_metric s w hs hw

theorem binary_margin {X E : Type} [Fintype E] (s : E → X → Bool) (w : E → ℚ)
    (δ : ℚ) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i) (hh : Heavy s w δ) : Margin (cutDist s w) δ :=
  ThresholdCutoffProof.binary_margin s w δ hs hb hw hh

theorem edge_barrier {X E : Type} [Fintype E] (s : E → X → Bool) (w : E → ℚ)
    (f : X → Fin 4) (k : E) (depth : ℚ) (ha : Around s f k) (hs : Compatible s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e) :
    Barrier (cutDist s w) depth f :=
  ThresholdCutoffProof.edge_barrier s w f k depth ha hs hw hl

theorem nni_witness {X E : Type} [Fintype E] [DecidableEq E]
    (s : E → X → Bool) (w : E → ℚ) (f : X → Fin 4) (k : E) (depth : ℚ)
    (ha : Around s f k) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e) :
    let s' := exchange s f k
    Compatible s' ∧ BinaryCuts s' ∧
    (∀ a b c e, Display (cutDist s w) a b c e →
      width (cutDist s w) a b c e < depth → Display (cutDist s' w) a b c e) ∧
    ∃ a b c e, Display (cutDist s w) a b c e ∧ Display (cutDist s' w) a c b e :=
  ThresholdCutoffProof.nni_witness s w f k depth ha hs hb hw hl

theorem closure_sound {X : Type} (D : Distance X) (Q : ThresholdCutoff.Rel X)
    (hs : SymmDist D) (ht : TreeIneq D) (h : Sound D Q) :
    Sound D (Deduce Q) :=
  ThresholdCutoffProof.closure_sound D Q hs ht h

theorem cherry_recovery {X : Type} [Fintype X] [DecidableEq X] (D : Distance X)
    (Q : ThresholdCutoff.Rel X) (hs : SymmDist D) (ht : TreeIneq D)
    (h : Sound D Q) (hc : Cherry D Q Finset.univ) :
    Complete Q ∧ ¬ Conflict Q ∧ Deduce Q = Display D :=
  ThresholdCutoffProof.cherry_recovery D Q hs ht h hc

theorem short_incomplete {X : Type} (D : Distance X) (Q : ThresholdCutoff.Rel X)
    (depth : ℚ) (f : X → Fin 4) (hb : Barrier D depth f)
    (hs : SymmDist D) (ht : TreeIneq D) (h : Sound D Q)
    (hshort : ∀ a b c e, Q a b c e → width D a b c e < depth) : ¬ Complete Q :=
  ThresholdCutoffProof.short_incomplete D Q depth f hb hs ht h hshort

theorem exact_closure {X : Type} [Fintype X] [DecidableEq X]
    (D : Distance X) (depth q : ℚ) (f : X → Fin 4)
    (hs : SymmDist D) (ht : TreeIneq D) (hb : Barrier D depth f)
    (hc : Certificate D D depth) (hm : Margin D 0) :
    Complete (Input D q) ↔ depth ≤ q :=
  ThresholdCutoffProof.exact_closure D depth q f hs ht hb hc hm

theorem family_lower {X E : Type} [Fintype E] [DecidableEq E]
    (s : E → X → Bool) (w : E → ℚ) (f : X → Fin 4) (k : E) (depth q : ℚ)
    (ha : Around s f k) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e)
    (P : Finset X → Prop) (hp : ∀ S, P S → Clique (cutDist s w) q S)
    (hd : Determines (cutDist s w) P) : depth ≤ q :=
  ThresholdCutoffProof.family_lower s w f k depth q ha hs hb hw hl P hp hd

theorem maximal_cutoff {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (s : E → X → Bool) (w : E → ℚ) (f : X → Fin 4) (k : E) (depth q : ℚ)
    (ha : Around s f k) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e)
    (hcert : Certificate (cutDist s w) (cutDist s w) depth) :
    Determines (cutDist s w) (MaxClique (cutDist s w) q) ↔ depth ≤ q :=
  ThresholdCutoffProof.maximal_cutoff s w f k depth q ha hs hb hw hl hcert

theorem sparse_optimum {X : Type} [Fintype X] [DecidableEq X]
    (d D : Distance X) (depth δ : ℚ)
    (hn : 4 ≤ Fintype.card X) (hs : SymmDist D) (ht : TreeIneq D)
    (hδ : 0 ≤ δ) (hg : goodShort d D (depth + δ) δ)
    (hc : Certificate D D depth) :
    ∃ t, firstAt d (Certificate D d) t ∧ t ≤ depth + δ ∧
      (∀ a b c e, Display D a b c e → width d a b c e ≤ t →
        width D a b c e ≤ depth + 2*δ) ∧
      Deduce (fun a b c e => Display D a b c e ∧ width d a b c e ≤ t) = Display D :=
  ThresholdCutoffProof.sparse_optimum d D depth δ hn hs ht hδ hg hc

theorem noisy_recovery {X : Type} [Fintype X] [DecidableEq X]
    (d D : Distance X) (depth δ : ℚ) (f : X → Fin 4)
    (hs : SymmDist D) (ht : TreeIneq D) (hb : Barrier D depth f)
    (hc : Certificate D D depth) (hδ : 0 ≤ δ) (hm : Margin D δ)
    (hg : goodShort d D (depth + δ) δ) :
    ∃ q t, firstAt d (Success d) q ∧ firstAt d (Certificate D d) t ∧
      depth - δ ≤ q ∧ q ≤ t ∧ t ≤ depth + δ ∧
      Complete (Input d q) ∧ ¬ Conflict (Input d q) ∧ Deduce (Input d q) = Display D :=
  ThresholdCutoffProof.noisy_recovery d D depth δ f hs ht hb hc hδ hm hg

theorem elimination {X : Type} (D : Distance X) (r : ℚ)
    (hs : SymmDist D) (ht : TreeIneq D) : HasElimination D r :=
  ThresholdCutoffProof.elimination D r hs ht

theorem cycle_chord {X : Type} (D : Distance X) (r : ℚ) (a b c e : X)
    (hs : SymmDist D) (ht : TreeIneq D)
    (hab : D a b ≤ r) (hbc : D b c ≤ r) (hce : D c e ≤ r) (hea : D e a ≤ r) :
    D a c ≤ r ∨ D b e ≤ r :=
  ThresholdCutoffProof.cycle_chord D r a b c e hs ht hab hbc hce hea

theorem fill_lower {X E : Type} (d : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (q t r : ℚ) (hf : feasibleCompletion d path q t r u)
    (hs : SymmDist (pathDistance path u)) (ht : TreeIneq (pathDistance path u))
    (a b c e : X) (he : Distinct a b c e)
    (hab : d a b ≤ q) (hbc : d b c ≤ q) (hce : d c e ≤ q) (hea : d e a ≤ q) :
    min (d a c) (d b e) ≤ t :=
  ThresholdCutoffProof.fill_lower d path u q t r hf hs ht a b c e he hab hbc hce hea

theorem least_completion {X E : Type} [Fintype X] [Fintype E] (d : Distance X)
    (path : X → X → Finset E) (w : E → ℚ) (depth δ q : ℚ)
    (hmetric : ∀ u : E → ℚ, (∀ e, 0 < u e) →
      SymmDist (pathDistance path u) ∧ TreeIneq (pathDistance path u))
    (hp : ∀ e, 0 < w e) (hδ : 0 ≤ δ)
    (hgood : goodShort d (pathDistance path w) (depth + 3*δ) δ)
    (hq : q ≤ depth + δ) (hw : ∃ x y, x ≠ y ∧ q = d x y) :
    ∃ t, firstAt d (MayFit d path q) t ∧ t ≤ q + 2*δ ∧
      ∀ u r, feasibleCompletion d path q t r u →
        HasElimination (pathDistance path u) r ∧
        (∀ x y, thresholdEdge d q x y → thresholdEdge (pathDistance path u) r x y) ∧
        (∀ x y, thresholdEdge (pathDistance path u) r x y → thresholdEdge d t x y) ∧
        ∀ x y, thresholdEdge (pathDistance path u) r x y →
          thresholdEdge (pathDistance path w) (depth + 4*δ) x y :=
  ThresholdCutoffProof.least_completion d path w depth δ q hmetric hp hδ hgood hq hw

theorem completion_determines {X : Type} [Fintype X] [DecidableEq X]
    (D d u : Distance X) (q r : ℚ)
    (hs : SymmDist D) (ht : TreeIneq D) (hu : SymmDist u) (hd : Sound D (Input d q))
    (hc : Complete (Input d q))
    (hi : ∀ x y, thresholdEdge d q x y → thresholdEdge u r x y) :
    Determines D (MaxClique u r) :=
  ThresholdCutoffProof.completion_determines D d u q r hs ht hu hd hc hi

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
        ∀ S, Clique (cutDist s u) r S → Clique D (depth + 4*δ) S) :=
  ThresholdCutoffProof.joint_recovery s w d f k depth δ ha hs hb hw hδ hh hl hcert hg

theorem pooled_input {X : Type} [Fintype X] [DecidableEq X]
    (d u : Distance X) (q r w : ℚ) (P : Finset X → Prop)
    (hu : SymmDist u) (hi : ∀ x y, thresholdEdge d q x y → thresholdEdge u r x y)
    (hw : w ≤ q)
    (hp : ∀ S, MaxClique u r S → ∃ V, S ⊆ V ∧ BagCover u r P V) :
    Pool d w P = Input d w :=
  ThresholdCutoffProof.pooled_input d u q r w P hu hi hw hp

theorem capped_search {X : Type} [Fintype X] [DecidableEq X]
    (d D : Distance X) (depth δ : ℚ) (f : X → Fin 4)
    (hs : SymmDist D) (ht : TreeIneq D) (hb : Barrier D depth f)
    (hc : Certificate D D depth) (hδ : 0 ≤ δ) (hm : Margin D δ)
    (hg : goodShort d D (depth + δ) δ) (b : ℕ) (t : ℚ)
    (ha : ∃ x y, x ≠ y ∧ Affordable d b t (d x y)) :
    ∃ Q q, (∃ x y, x ≠ y ∧ Q = d x y) ∧ Affordable d b t Q ∧
      (∀ x y, x ≠ y → (Affordable d b t (d x y) ↔ d x y ≤ Q)) ∧
      firstAt d (Success d) q ∧ depth - δ ≤ q ∧ q ≤ depth + δ ∧
      ((∃ x y, x ≠ y ∧ Affordable d b t (d x y) ∧ Complete (Input d (d x y))) ↔ q ≤ Q) ∧
      ∀ u r P, Fits d b t Q u r →
        (∀ S, MaxClique u r S → ∃ V, S ⊆ V ∧ BagCover u r P V) →
        (∀ w, w ≤ Q → Pool d w P = Input d w) ∧
        (q ≤ Q → Complete (Pool d q P) ∧ ¬ Conflict (Pool d q P) ∧
          Deduce (Pool d q P) = Display D) :=
  ThresholdCutoffProof.capped_search d D depth δ f hs ht hb hc hδ hm hg b t ha

theorem oracle_budget {X : Type} (d D : Distance X) (depth δ q t : ℚ) (b : ℕ)
    (hs : SymmDist D) (ht : TreeIneq D)
    (hδ : 0 ≤ δ) (hq : q ≤ depth + δ) (hg : goodShort d D (depth + 3 * δ) δ)
    (hb : ∀ S, Clique D (q + δ) S → S.card ≤ b) (hw : q + 2*δ ≤ t) :
    Affordable d b t q :=
  ThresholdCutoffProof.oracle_budget d D depth δ q t b hs ht hδ hq hg hb hw

theorem exact_budget {X : Type} (D : Distance X) (q t : ℚ) (b : ℕ)
    (hs : SymmDist D) (ht : TreeIneq D) (hw : ∃ x y, x ≠ y ∧ q = D x y) :
    Affordable D b t q ↔ q ≤ t ∧ ∀ S, Clique D q S → S.card ≤ b :=
  ThresholdCutoffProof.exact_budget D q t b hs ht hw

end ThresholdCutoffChallenge
