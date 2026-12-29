module

public import CompatibleCuts

@[expose] public section
namespace CompatibleCutsChallenge

open CompatibleCuts Finset

theorem inputTriplets_card {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E) :
    (inputTriplets E).card = 2 * E.card := by
  exact CompatibleCuts.inputTriplets_card E hE

theorem inputScore_eq_score {V : Type*} [Fintype V] [LinearOrder V] (H : Hierarchy V) (E : Finset (V × V))
    (hE : SimpleEdges E) : inputScore H E = score H E := by
  exact CompatibleCuts.inputScore_eq_score H E hE

theorem compatible_input {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E)
    (hn : 2 ≤ Fintype.card V) :
    IsTree (starTree (id : V → V)) ∧
    (starTree (id : V → V)).card = Fintype.card V + 1 ∧
    ∀ e ∈ inputTriplets E, PrivateDisplay (starTree (id : V → V)) e.1 e.2 := by
  exact CompatibleCuts.compatible_input E hE hn

theorem occurrences_exact {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E) (v : V) :
    occurrence E v false = 2 * degree E v ∧ occurrence E v true = degree E v := by
  exact CompatibleCuts.occurrences_exact E hE v

theorem bounded_occurrences {V : Type*} [Fintype V] [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E)
    (hdeg : ∀ v, degree E v ≤ 3) (v : V) :
    occurrence E v false ≤ 6 ∧ occurrence E v true ≤ 3 := by
  exact CompatibleCuts.bounded_occurrences E hE hdeg v

theorem exists_surjective_refinement {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (c : V → C)
    (hcard : Fintype.card C ≤ Fintype.card V) :
    ∃ d : V → C, Function.Surjective d ∧ RefinesColoring c d := by
  exact CompatibleCuts.exists_surjective_refinement c hcard

theorem two_node_extract {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (hH : IsTree H) (hcard : H.card = 2)
    (E : Finset (V × V)) :
    ∃ c : V → Fin 2, score H E ≤ cutScore E c := by
  exact CompatibleCuts.two_node_extract H hH hcard E

theorem two_node_construct {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (c : V → Fin 2)
    (hn : 2 ≤ Fintype.card V) :
    ∃ H : Hierarchy V, IsTree H ∧ H.card = 2 ∧ cutScore E c ≤ score H E := by
  exact CompatibleCuts.two_node_construct E c hn

theorem many_node_extract {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (hH : IsTree H) {k : ℕ}
    (hk : 2 ≤ k) (hcard : H.card = k + 1) (E : Finset (V × V)) :
    ∃ c : V → Fin k, score H E ≤ 2 * cutScore E c := by
  exact CompatibleCuts.many_node_extract H hH hk hcard E

theorem many_node_construct {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (c : V → Fin k) :
    ∃ H : Hierarchy V, IsTree H ∧ H.card = k + 1 ∧
      2 * cutScore E c ≤ score H E := by
  exact CompatibleCuts.many_node_construct E hk hn c

theorem two_node_threshold {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) (b : ℕ) :
    TreeThreshold E 2 b ↔ CutThreshold E 2 b := by
  exact CompatibleCuts.two_node_threshold E hn b

theorem many_node_threshold {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (b : ℕ) :
    TreeThreshold E (k + 1) (2 * b) ↔ CutThreshold E k b := by
  exact CompatibleCuts.many_node_threshold E hk hn b

theorem one_node_optimum {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) : treeOpt E 1 = 0 := by
  exact CompatibleCuts.one_node_optimum E

theorem two_node_optimum {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) :
    treeOpt E 2 = cutOpt E 2 := by
  exact CompatibleCuts.two_node_optimum E hn

theorem many_node_optimum {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) : treeOpt E (k + 1) = 2 * cutOpt E k := by
  exact CompatibleCuts.many_node_optimum E hk hn

theorem pair_minimum_exists {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (hH : IsTree H) (v : V) :
    ∃ A ∈ H, (v, false) ∈ A ∧ (v, true) ∈ A ∧
      ∀ B ∈ H, (v, false) ∈ B → (v, true) ∈ B → A ⊆ B := by
  exact CompatibleCuts.pair_minimum_exists H hH v

theorem displayed_pair_separates {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (hH : IsTree H) {u v : V}
    (h : PrivateDisplay H u v) :
    pairClade H hH u ≠ univ ∧ pairClade H hH u ≠ pairClade H hH v := by
  exact CompatibleCuts.displayed_pair_separates H hH h

theorem destination_card {V : Type*} [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E) (v : V) :
    (destinations E v).card = degree E v := by
  exact CompatibleCuts.destination_card E hE v

theorem tag_load {V : Type*} [LinearOrder V] (E T : Finset (V × V)) (hE : SimpleEdges E) (v : V) (b : Bool) :
    taggedLoad T E v b =
      degree E v + ((destinations E v).filter (fun e => b = decide (e ∈ T))).card := by
  exact CompatibleCuts.tag_load E T hE v b

theorem balanced_tags {V : Type*} [LinearOrder V] (E : Finset (V × V)) (hE : SimpleEdges E) :
    ∃ T : Finset (V × V), ∀ (v : V) (b : Bool),
      taggedLoad T E v b ≤ degree E v + (degree E v + 1) / 2 := by
  exact CompatibleCuts.balanced_tags E hE

theorem tag_separates {V : Type*} [Fintype V] [DecidableEq V] (T : Finset (V × V)) (H : Hierarchy V)
    (hH : IsTree H) {u v : V} (h : Tagged T H u v) :
    pairClade H hH u ≠ univ ∧ pairClade H hH u ≠ pairClade H hH v := by
  exact CompatibleCuts.tag_separates T H hH h

theorem tags_on_blocks {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C] (c : V → C)
    (H : Hierarchy V) (hc : ∀ A ∈ H, A = univ ∨ ∃ i, A = block c i)
    (T : Finset (V × V)) (u v : V) : Tagged T H u v ↔ PrivateDisplay H u v := by
  exact CompatibleCuts.tags_on_blocks c H hc T u v

theorem tag_blocks_score {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C] (c : V → C)
    (H : Hierarchy V) (hc : ∀ A ∈ H, A = univ ∨ ∃ i, A = block c i)
    (T E : Finset (V × V)) : taggedScore T H E = score H E := by
  exact CompatibleCuts.tag_blocks_score c H hc T E

theorem tagged_compatible  {W : Type*} [Fintype W] [LinearOrder W]
    (T E : Finset (W × W)) (hE : SimpleEdges E) (hn : 2 ≤ Fintype.card W) :
    ∀ e ∈ inputTriplets E, Tagged T (starTree (id : W → W)) e.1 e.2 := by
  exact CompatibleCuts.tagged_compatible T E hE hn

theorem tagged_two_extract {V : Type*} [Fintype V] [DecidableEq V] (T E : Finset (V × V)) (H : Hierarchy V) (hH : IsTree H)
    (hcard : H.card = 2) : ∃ c : V → Fin 2, taggedScore T H E ≤ cutScore E c := by
  exact CompatibleCuts.tagged_two_extract T E H hH hcard

theorem tagged_many_extract {V : Type*} [Fintype V] [DecidableEq V] (T : Finset (V × V)) (H : Hierarchy V) (hH : IsTree H) {k : ℕ}
    (hk : 2 ≤ k) (hcard : H.card = k + 1) (E : Finset (V × V)) :
    ∃ c : V → Fin k, taggedScore T H E ≤ 2 * cutScore E c := by
  exact CompatibleCuts.tagged_many_extract T H hH hk hcard E

theorem tagged_two_optimum {V : Type*} [Fintype V] [DecidableEq V] (T E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) :
    OptimumAt T E 2 (cutOpt E 2) := by
  exact CompatibleCuts.tagged_two_optimum T E hn

theorem tagged_many_optimum {V : Type*} [Fintype V] [DecidableEq V] (T E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) : OptimumAt T E (k + 1) (2 * cutOpt E k) := by
  exact CompatibleCuts.tagged_many_optimum T E hk hn

theorem palette_decode {C : Type*} [Fintype C] [LinearOrder C] (a b : C) (x y p : C → C)
    (good : ∀ g ∈ guardSet a b, guardCross x y p g)
    (cut : x a ≠ y a) : decode a b x ≠ decode a b y := by
  exact CompatibleCuts.palette_decode a b x y p good cut

theorem edge_upper {C : Type*} [Fintype C] [LinearOrder C] (a b : C) (x y p : C → C) :
    edgeReward a b x y p ≤ (guardSet a b).card + indicator (decode a b x ≠ decode a b y) := by
  exact CompatibleCuts.edge_upper a b x y p

theorem edge_paint {C : Type*} [Fintype C] [LinearOrder C] (a b : C) (hab : a ≠ b) (u v : Fin 2) :
    edgeReward a b (paint a b u) (paint a b v) id =
      (guardSet a b).card + indicator (u ≠ v) := by
  exact CompatibleCuts.edge_paint a b hab u v

theorem palette_extract {C : Type*} [Fintype C] [LinearOrder C] {V : Type*} (a b : C) (E : Finset (V × V)) (x : V → C → C) (p : V × V → C → C) :
    graphReward a b E x p ≤ E.card * (guardSet a b).card +
      cutScore E (fun v => decode a b (x v)) := by
  exact CompatibleCuts.palette_extract a b E x p

theorem palette_construct {C : Type*} [Fintype C] [LinearOrder C] {V : Type*} (a b : C) (hab : a ≠ b) (E : Finset (V × V)) (c : V → Fin 2) :
    graphReward a b E (fun v => paint a b (c v)) (fun _ => id) =
      E.card * (guardSet a b).card + cutScore E c := by
  exact CompatibleCuts.palette_construct a b hab E c

theorem palette_optimum {C : Type*} [Fintype C] [LinearOrder C] {V : Type*} [Fintype V] [DecidableEq V] (a b : C) (hab : a ≠ b) (E : Finset (V × V)) :
    let M := E.card * (guardSet a b).card + cutOpt E 2
    (∀ x p, graphReward a b E x p ≤ M) ∧ ∃ x p, graphReward a b E x p = M := by
  exact CompatibleCuts.palette_optimum a b hab E

theorem tagged_inputs {V : Type*} [LinearOrder V] (T E : Finset (V × V)) (hE : SimpleEdges E) (H : Hierarchy V) :
    let triples := (inputTriplets E).image fun e =>
      ((e.1, false), (e.1, true), (e.2, decide (e ∈ T)))
    triples.card = 2 * E.card ∧
    (∑ r ∈ triples, indicator (Displays H r.1 r.2.1 r.2.2)) = taggedScore T H E := by
  exact CompatibleCuts.tagged_inputs T E hE H

end CompatibleCutsChallenge
