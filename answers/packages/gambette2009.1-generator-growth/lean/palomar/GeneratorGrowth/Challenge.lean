module

public import GeneratorGrowth.Defs
public import GeneratorGrowth.BridgeDefs

@[expose] public section

namespace GeneratorGrowthChallenge
open GeneratorGrowth Finset Filter Topology
open Real (log)
attribute [local instance] Classical.propDecidable

theorem root_reaches {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V}
    (hr : RootPattern G r) (hdag : Ranked G) (v : V) : Walk (Edge G) r v := by
  sorry

theorem no_ordinary_leaf {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Raw V} (h : SourceGood k G)
    (v : V) : ¬(indegree G v = 1 ∧ outdegree G v = 0) := by
  sorry

theorem source_dimensions {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Raw V}
    (h : SourceGood k G) :
    arcs G + 1 = Fintype.card V + k ∧ Fintype.card V < 3 * k := by
  sorry

theorem source_class_card_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (k : ℕ) :
    Fintype.card (SourceClass V k) = Fintype.card (SourceClass W k) := by
  sorry

theorem source_ordering {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Raw V}
    (hG : SourceGood k G) :
    ∃ P : Ordered V k, forget P.1.2 = G := by
  sorry

theorem ordered_rigidity {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {P : Ordered V k}
    (e : Equiv.Perm V)
    (ho : ∀ v j, (P.1.2 v j).map e = P.1.2 (e v) j) : e = Equiv.refl V := by
  sorry

theorem ordered_labelling_bound {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (OrderedClass V k) * (Fintype.card V).factorial ≤
      Fintype.card (Ordered V k) := by
  sorry

theorem source_class_le_ordered {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (SourceClass V k) ≤ Fintype.card (OrderedClass V k) := by
  sorry

section
variable {Vertex : Type*}

theorem assignment_realization {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) (f : A → B)
    (h : ∀ b, Fintype.card {a // f a = b} = capacity b) :
    ∃ E : A ≃ ((b : B) × Fin (capacity b)), ∀ a, (E a).1 = f a := by
  sorry

end

section
variable {Vertex : Type*}

theorem assignment_count {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) :
    Fintype.card (Assignments (A := A) capacity) ≤ (Fintype.card A).factorial := by
  sorry

end

section
variable {Vertex : Type*}

theorem weighted_assignments {A B : Type*} [Fintype A] [Fintype B] (capacity : B → ℕ) :
    Fintype.card (Assignments (A := A) capacity) * (∏ b, (capacity b).factorial) ≤
      (Fintype.card A).factorial := by
  sorry

end

theorem ordered_count {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (Ordered V k) ≤
      4 ^ Fintype.card V * (Fintype.card V + k - 1).factorial := by
  sorry

theorem source_count_by_vertices {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (SourceClass V k) * (Fintype.card V).factorial ≤
      4 ^ Fintype.card V * (Fintype.card V + k - 1).factorial := by
  sorry

theorem sink_count {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (Ordered V k) * 2^k ≤
      Fintype.card V * (Fintype.card V).choose k *
        k.choose (Fintype.card V+1-2*k) * (Fintype.card V+k-1).factorial := by
  sorry

theorem typed_count {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (Ordered V k) ≤
      Fintype.card V * (Fintype.card V).choose k * (Fintype.card V+k-1).factorial := by
  sorry

theorem port_bound {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (SourceClass V k) * (Fintype.card V).factorial ≤
      Fintype.card V * (Fintype.card V).choose k * (Fintype.card V+k-1).factorial := by
  sorry

theorem generator_upper (k : ℕ) (hk : 1 ≤ k) : g k ≤ (256 * k) ^ k := by
  sorry

theorem sink_upper (k : ℕ) (hk : 1 ≤ k) :
    g k * k.factorial * 2^k ≤
      (∑ s ∈ range (k+1), (3*k-1+s).choose (2*k) * k.choose s) * (2*k).factorial := by
  sorry

theorem sink_power (k : ℕ) (hk : 1 ≤ k) :
    2 * (g k * k.factorial) ≤ 12^k * (2*k).factorial := by
  sorry

theorem generator_ceiling (k : ℕ) (hk : 1 ≤ k) : 2 * g k ≤ (24*k)^k := by
  sorry

theorem factorial_envelope (k : ℕ) (hk : 1 ≤ k) : 2 * g k ≤ 48^k * k.factorial := by
  sorry

theorem binomial_upper (k : ℕ) (hk : 1 ≤ k) :
    g k * k.factorial ≤ (4*k).choose (2*k+1) * (2*k).factorial := by
  sorry

theorem sharp_upper (k : ℕ) (hk : 1 ≤ k) : g k ≤ (32*k)^k := by
  sorry

theorem node_card (q : ℕ) : Fintype.card (Node q) = 3 * q + 5 := by
  sorry

theorem matching_source_good {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    SourceGood (q + 2) (matching π) := by
  sorry

theorem matching_iso_variants {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (h : GraphIso (matching π) (matching σ)) : σ ∈ variants π := by
  sorry

theorem variants_card {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) : (variants π).card ≤ 8 := by
  sorry

theorem matching_lower (q : ℕ) :
    (q + 2).factorial ≤ 8 * Fintype.card (SourceClass (Node q) (q + 2)) := by
  sorry

theorem generator_lower (k : ℕ) (hk : 2 ≤ k) : k.factorial ≤ 8 * g k := by
  sorry

theorem generator_sandwich (k : ℕ) (hk : 2 ≤ k) :
    k.factorial ≤ 8 * g k ∧ g k ≤ (256 * k) ^ k := by
  sorry

theorem log_bounds (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ)*log k - k + log k / 2 + log (2 * Real.pi) / 2 - log 8 ≤ log (g k) ∧
    log (g k) ≤ (k : ℝ)*log k + k * log 24 := by
  sorry

theorem log_error :
    Asymptotics.IsBigO atTop (fun k : ℕ => log (g k) - (k : ℝ) * log k)
      (fun k : ℕ => (k : ℝ)) := by
  sorry

theorem log_growth :
    Tendsto (fun k : ℕ => log (g k) / ((k : ℝ) * log k)) atTop (𝓝 1) := by
  sorry

theorem excludes_branch {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V} (hr : RootPattern G r)
    (ha : Ranked G) (hb : Biconnected G)
    (S : Finset V) : ¬Branch G S := by
  sorry

theorem branch_of_cut {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V} (hr : RootPattern G r)
    (ha : Ranked G) (hb : ¬Biconnected G) :
    ∃ S, Branch G S := by
  sorry

theorem no_terminal_iff {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V} (hr : RootPattern G r)
    (ha : Ranked G) :
    (¬ ∃ S, Terminal G S) ↔ Biconnected G := by
  sorry

theorem terminal_disjoint {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V} {S T : Finset V}
    (hr : RootPattern G r) (ha : Ranked G)
    (h : Terminal G S) (k : Terminal G T) (ne : S ≠ T) : Disjoint S T := by
  sorry

theorem terminal_map {V : Type*} {G : Raw V} {S : Finset V} {p : Equiv.Perm V} (hp : Preserves G p)
    (h : Terminal G S) :
    Terminal G (S.map p.toEmbedding) := by
  sorry

theorem inside_in {V : Type*} [Fintype V] {G : Raw V} {x y : V} {S : Finset V} (h : Pendant G S x y)
    (v : S) (ne : v.1 ≠ y) :
    indegree (inside G S) v = indegree G v.1 := by
  sorry

theorem inside_out {V : Type*} [Fintype V] {G : Raw V} {x y : V} {S : Finset V} (h : Pendant G S x y)
    (v : S) :
    outdegree (inside G S) v = outdegree G v.1 := by
  sorry

theorem inside_root {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r x y : V} {S : Finset V}
    (hr : RootPattern G r) (ha : Ranked G)
    (hleaf : ∀ v, ¬(indegree G v = 1 ∧ outdegree G v = 0))
    (h : Pendant G S x y) :
    indegree G y = 1 ∧ RootPattern (inside G S) ⟨y,h.2.1⟩ := by
  sorry

theorem terminal_inside {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r x y : V} {S : Finset V}
    (hr : RootPattern G r) (ha : Ranked G)
    (hleaf : ∀ v, ¬(indegree G v = 1 ∧ outdegree G v = 0))
    (h : Pendant G S x y) :
    Terminal G S ↔ Biconnected (inside G S) := by
  sorry

theorem terminal_generator {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {S : Finset V} {k : ℕ}
    (hc : Candidate k G) (ht : Terminal G S) :
    ∃ j, 0 < j ∧ SourceGood j (inside G S) := by
  sorry

theorem marking_weight {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V} (hr : RootPattern G r)
    (ha : Ranked G) (p : Equiv.Perm V) :
    markWeight G p = if Biconnected G then 1 else 0 := by
  sorry

theorem burnside {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    (∑ G : {G : Raw V // SourceGood k G}, Fintype.card {p // Preserves G.1 p}) =
      Fintype.card (SourceClass V k) * (Fintype.card V).factorial := by
  sorry

theorem signed_count {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    signedCount V k =
      (Fintype.card (SourceClass V k) : ℤ) * (Fintype.card V).factorial := by
  sorry

theorem generator_signed (k : ℕ) :
    (g k : ℚ) = ∑ n ∈ range (3*k), (signedCount (Fin n) k : ℚ) / n.factorial := by
  sorry

theorem extension_count {I : Type*} [Fintype I] [DecidableEq I] {W : I → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (G : ∀ i, Raw (W i)) (p : Equiv.Perm I) :
    Fintype.card (∀ i, {e : W i ≃ W (p i) // ∀ u v, G i u v = G (p i) (e u) (e v)}) =
      if ∀ i, GraphIso (G i) (G (p i)) then ∏ i, Fintype.card {q // Preserves (G i) q}
      else 0 := by
  sorry

theorem binary_cycles {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V}
    (hr : RootPattern G r) (ha : Ranked G) {p : Equiv.Perm V} (hp : Preserves G p)
    (v : V) : ∃ j : ℕ, Function.minimalPeriod p v = 2^j := by
  sorry

theorem batch_weight {A : Type*} (S : Finset A) (h : S.Nonempty) :
    (∑ B ∈ S.powerset with B.Nonempty, -((-1 : ℤ)^B.card)) = 1 := by
  sorry

end GeneratorGrowthChallenge
