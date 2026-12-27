module

public import CoopSplitRefinement

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset A2 Choices
open scoped BigOperators NNReal
variable {m : ℕ}

theorem path_lower_bound (G : Graph m) (w : Fin m → ℝ≥0)
    (bits : ℕ → Finset (Fin m)) (hb : compatible G bits)
    {x y : ℕ} {c : ℝ≥0} (hp : PathWeight G w x y c) :
    hamming w bits x y ≤ c := by
  exact Proof.path_lower_bound G w bits hb hp

theorem subdivision_distance (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (w : Fin m → ℝ≥0) (x y : ℕ) (hx : x < base) (hy : y < base) (c : ℝ≥0) :
    IsDistance (refined G base orders) w x y c ↔ IsDistance G w x y c := by
  exact Proof.subdivision_distance G base hbase orders ho w x y hx hy c

theorem subdivision_cut (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (s : Fin m) (x y : ℕ) (hx : x < base) (hy : y < base) :
    Reach (without (refined G base orders) s) x y ↔ Reach (without G s) x y := by
  exact Proof.subdivision_cut G base hbase orders ho s x y hx hy

theorem subdivision_attach (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (s : Fin m) (v : ℕ) (h : v ∈ vertices (refined G base orders)) :
    ∃ u, u ∈ vertices G ∧ u < base ∧ Reach (without (refined G base orders) s) v u := by
  exact Proof.subdivision_attach G base hbase orders ho s v h

theorem extend_bits (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (B : ℕ → Finset (Fin m)) (hb : compatible G B) :
    ∃ D : ℕ → Finset (Fin m), compatible (refined G base orders) D ∧ ∀ v < base, D v = B v := by
  exact Proof.extend_bits G base hbase orders ho B hb

theorem minimal_cuts (G : Graph m) (B : ℕ → Finset (Fin m)) (hb : compatible G B)
    (X : Finset ℕ) (w : Fin m → ℝ≥0) (hw : ∀ s, 0 < w s)
    (dist : ∀ x ∈ X, ∀ y ∈ X, PathWeight G w x y (hamming w B x y))
    (minimal : ∀ H : Graph m, H ⊆ G →
      (∀ x ∈ X, ∀ y ∈ X, PathWeight H w x y (hamming w B x y)) →
      vertices G ⊆ vertices H)
    (base : ℕ) (hbase : coreBelow G base) (hX : ∀ x ∈ X, x < base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders) (s : Fin m) :
    (∀ x ∈ X, ∀ y ∈ X, Reach (without (refined G base orders) s) x y ↔ ¬gap B s x y) ∧
    ∀ v ∈ vertices (refined G base orders), ∃ x ∈ X,
      Reach (without (refined G base orders) s) v x := by
  exact Proof.minimal_cuts G B hb X w hw dist minimal base hbase hX orders ho s

theorem essential_minimal (G : Graph m) (B : ℕ → Finset (Fin m)) (hb : compatible G B)
    (X : Finset ℕ) (w : Fin m → ℝ≥0)
    (he : ∀ e ∈ G, ∃ x ∈ X, ∃ y ∈ X,
      ¬IsDistance (G.filter (· ≠ e)) w x y (hamming w B x y))
    (H : Graph m) (hH : H ⊆ G)
    (hd : ∀ x ∈ X, ∀ y ∈ X, PathWeight H w x y (hamming w B x y)) :
    vertices G ⊆ vertices H := by
  exact Proof.essential_minimal G B hb X w he H hH hd

theorem cascade :
    Cut.outer.call Cut.inner ∧ Cut.inner.call Cut.base ∧
    Cut.outer.polygon = Cut.outside ∧ Cut.inner.polygon = Cut.inside ∧
    Cut.base.names = [14,15] ∧ Cut.base.chords = [⟨0,1,{2,4}⟩] ∧
    Cut.chord = [⟨14,15,{2,4}⟩] := by
  exact Proof.cascade

theorem pruning :
    A2.prune Cut.outer Cut.faces Cut.inside Cut.drops ∧
    Cut.core = Cut.outside ++ Cut.inside.filter (· ∉ Cut.drops) ++ Cut.chord ∧
    Cut.network = Cut.core ++ Cut.pendants := by
  exact Proof.pruning

theorem perimeter (w : Fin 20 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    (∀ e ∈ Cut.inside, ∃ i ∈ Cut.inner.names, ∃ j ∈ Cut.inner.names, ∃ d,
      IsDistance (Cut.inside ++ Cut.chord) w i j d ∧
      ¬IsDistance ((Cut.inside ++ Cut.chord).filter (· ≠ e)) w i j d) ∧
    (∀ e ∈ Cut.outside, ∃ i ∈ Cut.outer.names, ∃ j ∈ Cut.outer.names, ∃ d,
      IsDistance Cut.core w i j d ∧ ¬IsDistance (Cut.core.filter (· ≠ e)) w i j d) := by
  exact Proof.perimeter w hw

theorem leaf_network : Cut.isolates ∧ coop Cut.network 16 12 := by
  exact Proof.leaf_network

theorem cut_failure (base : ℕ) (hb : 28 ≤ base)
    (orders : Fin Cut.network.length → List (Fin 20))
    (ho : ValidOrders Cut.network orders) :
    let H := refined Cut.network base orders
    (∀ i : Fin 12, 16+i.val ∈ vertices H) ∧
    ∀ v ∈ ({14,15} : Finset ℕ), v ∈ vertices H ∧
      ∀ t : ℕ, t < 28 → Reach (without H 2) v t → v = t := by
  exact Proof.cut_failure base hb orders ho

theorem counterexample :
    Cut.history Cut.network ∧ A2.coop Cut.network 16 12 ∧
    (∃ orders, ValidOrders Cut.network orders) ∧
    ∀ base : ℕ, 28 ≤ base →
      ¬∃ orders, ValidOrders Cut.network orders ∧
        A2.access (refined Cut.network base orders) 2 16 12 := by
  exact Proof.counterexample

theorem arbitrary_labels (H : Graph 20) (h : pieceBudget Cut.network H 28 Cut.price)
    (v : ℕ) (hv : v = 14 ∨ v = 15) (i : Fin 12) :
    ¬Reach (without H 2) v (16+i.val) := by
  exact Proof.arbitrary_labels H h v hv i

theorem metric_defect (w : Fin 20 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    compatible Cut.network Cut.fullBits ∧
    (∀ i j : Fin 12, ∀ a ∈ Cut.input.chords, ∀ s ∈ a.labels,
      gap Cut.fullBits s (16+i.val) (16+j.val) ↔ Cut.separates a i.val j.val) ∧
    ∀ c, PathWeight Cut.network w 16 21 c → hamming w Cut.fullBits 16 21 < c := by
  exact Proof.metric_defect w hw

theorem witness_partition :
    cutAdmissible {1, 7, 10} ∧ (∀ cuts, cutAdmissible cuts → 3 ≤ cuts.card) ∧
    greedy = [1, 7, 10] := by
  exact Proof.witness_partition

theorem witness_call :
    Witness.input.call Witness.tree ∧
    Witness.input.polygon ++ Witness.path = witness ∧
    (∀ a ∈ Witness.tree.chords, ∀ b ∈ Witness.tree.chords, ¬crosses a b) ∧
    (∀ t : Fin 6, ∃ a ∈ Witness.input.chords,
      a.labels = {t} ∧ (a.lo,a.hi) = gapPairs t) ∧
    (∀ i : Fin 12, (Witness.input.endpoint i.val).labels = {endpointWord i}) := by
  exact Proof.witness_call

theorem witness_distances (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    compatible witness coreBits ∧
    (∀ i j : Fin 7, IsDistance witness w i.val j.val (target w i j)) ∧
    (∀ e ∈ witness, ∃ i j : Fin 7,
      ¬ IsDistance (witness.filter (· ≠ e)) w i.val j.val (target w i j)) ∧
    hamming w coreBits 7 3 = w 3 + w 4 ∧
    IsDistance witness w 7 3 (w 3 + w 4 + 2 * min (w 0) (w 1)) := by
  exact Proof.witness_distances w hw

theorem witness_no_geodesic_subdivision (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s)
    (orders : Fin witness.length → List (Fin 6)) (ho : ValidOrders witness orders) :
    ¬ IsDistance (refined witness 9 orders) w 7 3 (hamming w coreBits 7 3) := by
  exact Proof.witness_no_geodesic_subdivision w hw orders ho

theorem witness_repetition
    (orders : Fin witness.length → List (Fin 6)) (ho : ValidOrders witness orders) :
    let H := refined witness 9 orders
    Reach H 7 3 ∧ ∀ l, WordPath H 7 3 l → ¬l.Nodup := by
  exact Proof.witness_repetition orders ho

theorem witness_cut (orders : Fin witness.length → List (Fin 6))
    (ho : ValidOrders witness orders) :
    let H := refined witness 9 orders
    (∀ s (i j : Fin 7), Reach (without H s) i.val j.val ↔ originalSide s i = originalSide s j) ∧
    (∀ s v, v ∈ vertices H → ∃ i : Fin 7, Reach (without H s) v i.val) := by
  exact Proof.witness_cut orders ho

theorem witness_cut_and_drawing :
    ∃ (orders : Fin witness.length → List (Fin 6)) (pos : ℕ → Point) (u : Fin 6 → Point),
      ValidOrders witness orders ∧
      let H := refined witness 9 orders
      hasPlaneDrawing H pos ∧ parallelDirections H pos u ∧
      (∀ s, (u s).1 ^ 2 + (u s).2 ^ 2 = 1) ∧
      (∀ s (i j : Fin 7), Reach (without H s) i.val j.val ↔ originalSide s i = originalSide s j) ∧
      (∀ s v, v ∈ vertices H → ∃ i : Fin 7, Reach (without H s) v i.val) := by
  exact Proof.witness_cut_and_drawing

theorem boolean_drawing {n : ℕ} (F : Options n m) (P : Pick n → ℕ → Point)
    (u : Fin m → Point) (h : localPoints F P) (p : Pick n) :
    draws (assemble F p) (P p) u ↔ passes F P u p := by
  exact Proof.boolean_drawing F P u h p

end CoopSplitRefinement
