module

public import QuartetOracle.CubicDefs
public import QuartetOracle.Defs
public import QuartetOracle.ProjectionDefs
public import QuartetOracle.SeamDefs

@[expose] public section

namespace QuartetOracleChallenge
open QuartetOracle
open scoped Classical

theorem reach_glue_iff {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W) (P : Sum V W → Prop)
    (x y : Sum V W) :
    Reach (Glue E F p q) P x y ↔ GlueForm E F p q P x y := by
  sorry

theorem quartet_prune_bridge {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W) (a b c d : V) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet E a b c d := by
  sorry

theorem quartet_move_bridge {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W) (hF : Connected F)
    (a b c : V) (d : W) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inr d) ↔
      Quartet E a b c p := by
  sorry

theorem quartet_bridge_split {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W) (a b : V)
    (c d : W) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inr c) (.inr d) ↔
      Reach E (fun _ => True) a b ∧ Reach F (fun _ => True) c d := by
  sorry

theorem quartet_bridge_crossing {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W) (a c : V)
    (b d : W) :
    ¬ Quartet (Glue E F p q) (.inl a) (.inr b) (.inl c) (.inr d) := by
  sorry

theorem quartet_star_four {V A B C D : Type} (E : Graph V)
    (FA : Graph A) (FB : Graph B) (FC : Graph C) (FD : Graph D)
    (hE : Symmetry E) (hAs : Symmetry FA) (hBs : Symmetry FB)
    (hCs : Symmetry FC) (hDs : Symmetry FD)
    (hA : Connected FA) (hB : Connected FB) (hC : Connected FC) (hD : Connected FD)
    (pa pb pc pd : V) (qa a : A) (qb b : B) (qc c : C) (qd d : D) :
    Quartet (StarFour E FA FB FC FD pa pb pc pd qa qb qc qd)
      (.inl (.inl (.inl (.inr a)))) (.inl (.inl (.inr b))) (.inl (.inr c)) (.inr d) ↔
      Quartet E pa pb pc pd := by
  sorry

theorem quartet_suppress {V : Type} (E : Graph V) (p q : V) (a b c d : V) :
    Quartet (Subdivided E p q) (some a) (some b) (some c) (some d) ↔
      Quartet (Suppressed E p q) a b c d := by
  sorry

theorem reduction_correct {Q R : Query} (h : Reduction Q R) : Q.valid ↔ R.valid := by
  sorry

theorem trace_correct {Q R : Query} (h : Trace Q R) : Q.valid ↔ R.valid := by
  sorry

theorem exhaustive_iff {V : Type} [Fintype V] [DecidableEq V]
    (E : Graph V) (a b c d : V) : Exhaustive E a b c d ↔ Quartet E a b c d := by
  sorry

theorem certified_kernel {Q : Query} {V : Type} [Fintype V] [DecidableEq V]
    (E : Graph V) (a b c d : V) (h : Trace Q (query E a b c d)) :
    Q.valid ↔ Exhaustive E a b c d := by
  sorry

theorem blob_branch_count (C : BlobCounts) : C.degreeThree + 2 = 2 * C.rank := by
  sorry

theorem four_port_kernel_bound (C : BlobCounts) (k marks kernel : ℕ)
    (hk : C.rank ≤ k) (hm : marks ≤ 4) (hker : kernel ≤ C.degreeThree + marks) :
    kernel ≤ 2 * k + 2 := by
  sorry

theorem cycle_four_port_bound (kernel : ℕ) (hker : kernel ≤ 4) : kernel ≤ 2 * 1 + 2 := by
  sorry

theorem signature_count (s : ℕ) :
    Fintype.card ((Fin 4 → Fin s) × Equiv.Perm (Fin 4)) = 24 * s ^ 4 := by
  sorry

theorem empty_side {I V W : Type} [Fintype I] (E : Graph V) (F : Graph W) (p : I → V) (q : I → W)
    (size : Fintype.card I ≤ 3) (hF : Connected F) (a b c d : V) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (shortcuts E p) a b c d := by
  sorry

theorem hub_replace {I V W : Type} [Fintype I] (E : Graph V) (F : Graph W) (p : I → V) (q : I → W)
    (size : Fintype.card I ≤ 3) (hF : Connected F) (a b c d : V) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (hub E p) (.inl a) (.inl b) (.inl c) (.inl d) := by
  sorry

theorem one_inside {V W : Type} (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (hF : Connected F) (a b c : V) (d : W) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inr d) ↔
      ∃ i, Quartet E a b c (p i) := by
  sorry

theorem one_hub {V W : Type} (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (hF : Connected F) (a b c : V) (d : W) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inr d) ↔
      Quartet (hub E p) (.inl a) (.inl b) (.inl c) (.inr ()) := by
  sorry

theorem same_side {V W : Type} (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (hE : Connected E) (hF : Connected F) (a b : V) (c d : W) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inr c) (.inr d) := by
  sorry

theorem crossing {V W : Type} (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (a b : V) (c d : W) :
    Quartet (seam E F p q) (.inl a) (.inr c) (.inl b) (.inr d) ↔
      ∃ i, Quartet E a (p i) b (p (!i)) ∧ Quartet F (q i) c (q (!i)) d := by
  sorry

theorem double_marks {V : Type} (E : Graph V) (p : Bool → V) (a b : V) (i : Bool) :
    Quartet (doubled E p) (.inl a) (.inr i) (.inl b) (.inr (!i)) ↔
      Quartet E a (p i) b (p (!i)) := by
  sorry

theorem join_link (A B : Segment) :
    (A.join B).link = product A.link B.link := by
  sorry

theorem path_product (A : Segment) (segments : List Segment) :
    (segments.foldl Segment.join A).link =
      (segments.map Segment.link).foldl product A.link := by
  sorry

theorem product_assoc (A B C : Transfer) :
    product (product A B) C = product A (product B C) := by
  sorry

theorem link_flip (A : Segment) (x y : Bool) :
    A.link x y ↔ A.link (!x) (!y) := by
  sorry

theorem link_count (A : Segment) :
    A.link = (counts A).allowed := by
  sorry

theorem count_product (A B : Counts) :
    product A.allowed B.allowed = (A.plus B).allowed := by
  sorry

theorem count_comm (A B : Counts) :
    product A.allowed B.allowed = product B.allowed A.allowed := by
  sorry

theorem totals_append (P L : List Segment) :
    totals (P ++ L) = (totals P).plus (totals L) := by
  sorry

theorem totals_diff (P L : List Segment) :
    (totals (P ++ L)).diff (totals P) = totals L := by
  sorry

theorem totals_reverse (L : List Segment) :
    totals L.reverse = totals L := by
  sorry

theorem prefix_link (A : Segment) (L P : List Segment) :
    (L.foldl Segment.join A).link =
      ((totals (P ++ A :: L)).diff (totals P)).allowed := by
  sorry

theorem circle_test (n a b c d : ℕ) (ha : a < n) (hb : b < n)
    (hc : c < n) (hd : d < n) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) :
    Quartet (rim n) a b c d ↔ ¬ alternates a b c d := by
  sorry

theorem theta_parallel (b : Bool) :
    Quartet (theta b) 2 3 4 5 := by
  sorry

theorem theta_aligned (b : Bool) :
    Quartet (theta b) 2 4 3 5 := by
  sorry

theorem theta_crossed (b : Bool) :
    Quartet (theta b) 2 5 3 4 ↔ b = false := by
  sorry

theorem arc_symmetry {V : Type} [DecidableEq V] [Fintype V] (G : Marked V) (S T : Finset V) :
    arcCount G S T = arcCount G T S := by
  sorry

theorem opposite_cut {V : Type} [DecidableEq V] [Fintype V] (G : Marked V) (S : Finset V) :
    (shoreEdges G Sᶜ).card = (shoreEdges G S).card := by
  sorry

theorem uncross {V : Type} [DecidableEq V] [Fintype V] (G : Marked V) (S T : Finset V) :
    (shoreEdges G S).card + (shoreEdges G T).card =
      (shoreEdges G (S ∩ T)).card + (shoreEdges G (S ∪ T)).card +
        2 * arcCount G (S \ T) (T \ S) := by
  sorry

theorem laminar {V : Type} [DecidableEq V] [Fintype V] (G : Marked V) (c : threeConnected G)
    (S T : Finset V)
    (s : (shoreEdges G S).card = 3) (t : (shoreEdges G T).card = 3)
    (out : (S ∪ T)ᶜ.Nonempty) :
    Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
  sorry

theorem saturation {V : Type} [DecidableEq V] (G : Marked V) [Fintype V] (X : Finset V)
    (hX : (border G X).card ≤ 3) :
    ∃ S : Finset V, X ⊆ S ∧ (border G S).card ≤ 3 ∧
      Set.InjOn (fun e : V × V => G.step e.1 e.2) ↑(shoreEdges G S) := by
  sorry

theorem full_border {V : Type} [DecidableEq V] [Fintype V]
    (G : Marked V) : 4 ≤ (border G Finset.univ).card := by
  sorry

theorem no_fan_guard {V : Type} [DecidableEq V] [Fintype V] (G : Marked V) (cuts : protectedCuts G)
    (fan : ¬∃ v, commonVertex G v) :
    guarded G := by
  sorry

theorem small_pockets {V : Type} [DecidableEq V] [Fintype V] (G : Marked V) (conn : threeConnected G)
    (guard : guarded G) :
    thinPockets G := by
  sorry

theorem thin_iff_guarded {V : Type} [DecidableEq V] [Fintype V] (G : Marked V) (conn : threeConnected G) :
    thinPockets G ↔ guarded G := by
  sorry

theorem minimal_cut {V A : Type} [DecidableEq V] [Fintype V] {G : Marked V} (P : Projection G A)
    (minimal : irreducible P) :
    protectedCuts G := by
  sorry

theorem fan_atom {V A : Type} [DecidableEq V] [Fintype V] {G : Marked V} (P : Projection G A) (v : V)
    (h : commonVertex G v) :
    ∀ i, P.trace i (P.host v) := by
  sorry

theorem minimal_pockets {V A : Type} [DecidableEq V] [Fintype V] {G : Marked V} (P : Projection G A)
    (minimal : irreducible P)
    (conn : threeConnected G) (none : ¬∃ a ∈ P.body, ∀ i, P.trace i a) :
    thinPockets G := by
  sorry

theorem atom_pockets {V : Type} [DecidableEq V] [Fintype V] {G : Marked V} (conn : threeConnected G)
    (atom : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card →
      (shoreEdges G S).card ≠ 3) (noFan : ¬∃ v, commonVertex G v) :
    thinPockets G := by
  sorry

theorem small_filler {V : Type} [DecidableEq V] {G : Marked V} (thin : thinPockets G)
    (E : Graph (Sum V (Fin 4)))
    (ext : extension G E) (S : Finset V) (T : Finset (Sum V (Fin 4)))
    (bag : exposed E S T) (size : T.card ≤ 3) : S.card ≤ 1 := by
  sorry

theorem pockets_criterion {V : Type} [DecidableEq V] [Fintype V]
    (G : Marked V) (conn : threeConnected G) :
    thinPockets G ↔ protectedCuts G ∧ ¬ ∃ v, commonVertex G v := by
  sorry

theorem maximal_extension {U : Type} [Finite U]
    (E : Graph U) (simple : simpleGraphRel E) (a b c d : U) :
    ¬Quartet E a b c d ↔ ∃ F, E ≤ F ∧ maximalFailure F a b c d := by
  sorry

theorem obstruction {V : Type} [DecidableEq V] [Fintype V]
    (G : Marked V) (thin : thinPockets G) (E : Graph (Sum V (Fin 4)))
    (simple : simpleGraphRel E) (inc : extension G E) :
    ¬Quartet E (.inr 0) (.inr 1) (.inr 2) (.inr 3) ↔
      ∃ F, E ≤ F ∧ maximalFailure F (.inr 0) (.inr 1) (.inr 2) (.inr 3) ∧
        ∀ S T, exposed F S T → T.card ≤ 3 → S.card ≤ 1 := by
  sorry

theorem deepest_top {I Z : Type} (H : Occurrences I Z)
    (labels : Finset I) (best : I) (hb : best ∈ labels)
    (deep : ∀ i ∈ labels, H.level (H.top i) ≤ H.level (H.top best)) :
    (∃ z, ∀ i ∈ labels, H.atNode i z) ↔
      ∀ i ∈ labels, H.atNode i (H.top best) := by
  sorry

theorem distance_sums (a b c d r : ℕ) :
    let u := (a + b) + (c + d)
    let v := (a + r + c) + (b + r + d)
    let w := (a + r + d) + (b + r + c)
    v = w ∧ v = u + 2 * r ∧ ((u < v) ↔ 0 < r) ∧ ((u = v) ↔ r = 0) := by
  sorry

theorem incidence_total {E C : Type} [Fintype E] [Fintype C] [DecidableEq E]
    (cut : C → Finset E) (h : ∀ c, (cut c).card = 3) :
    (∑ e : E, (1 + ∑ c : C, if e ∈ cut c then 1 else 0)) =
      Fintype.card E + 3 * Fintype.card C := by
  sorry

theorem enumeration_cost (N n build query : ℕ) (hn : 6 ≤ n) :
    build * N + query * n.choose 4 ≤ (build + query) * (N + n ^ 4) ∧
      n ^ 4 ≤ 384 * n.choose 4 := by
  sorry

theorem transcript {R B O : Type} [DecidableEq R]
    (T : ProbeTree R B O) (x y : R → B)
    (h : ∀ r ∈ T.rows x, x r = y r) :
    T.answer x = T.answer y := by
  sorry

theorem read_regions {I R : Type} [Fintype I] (change : I → R → Prop)
    (reads : Finset R) (hit : probeRegions change reads)
    (apart : ∀ i j r, change i r → change j r → i = j) :
    Fintype.card I ≤ reads.card := by
  sorry

theorem probe_bound {I R B O : Type} [Fintype I] [DecidableEq R]
    (T : ProbeTree R B O) (x : R → B) (variants : I → R → B)
    (different : ∀ i, T.answer x ≠ T.answer (variants i))
    (apart : ∀ i j r, x r ≠ variants i r → x r ≠ variants j r → i = j) :
    Fintype.card I ≤ (T.rows x).card := by
  sorry

end QuartetOracleChallenge
