module

public import HDPermutation.Main

@[expose] public section

/-! Proofs of the registered motif test statements. -/

noncomputable section

open scoped Classical

namespace HDPermutationChallenge

open HDPermutation
open scoped BigOperators

-- Source: HDPermutation/Automaton.lean
theorem automaton_correct (xs : List Letter) :
    run .clear xs = .seen ↔ HasHD (degap xs) := by
  apply HDPermutation.automaton_correct <;> assumption

-- Source: HDPermutation/Automaton.lean
theorem gap_transparent (q : Memory) (xs : List Letter) :
    run q (.gap :: xs) = run q xs := by
  apply HDPermutation.gap_transparent <;> assumption

-- Source: HDPermutation/Automaton.lean
theorem column_memory_card (r : ℕ) :
    Fintype.card (Fin r → Memory) = 3 ^ r := by
  apply HDPermutation.column_memory_card <;> assumption

-- Source: HDPermutation/Automaton.lean
theorem column_type_card (r : ℕ) :
    Fintype.card (Fin r → Letter) = 4 ^ r := by
  apply HDPermutation.column_type_card <;> assumption

-- Source: HDPermutation/Dynamic.lean
theorem grouped_correct {L C Q : Type*} [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (fuel : ℕ) (A : Finset L) (q : Q) :
    groupedCount next gate accept fuel (multiplicity typeOf A) q =
      labelledCount typeOf next gate accept fuel A q := by
  apply HDPermutation.grouped_correct <;> assumption

-- Source: HDPermutation/Orders.lean
theorem mem_labelOrders_full_iff {L : Type*} [DecidableEq L]
    (A : Finset L) (xs : List L) :
    xs ∈ labelOrders A.card A ↔ xs.Perm A.toList := by
  apply HDPermutation.mem_labelOrders_full_iff <;> assumption

-- Source: HDPermutation/Orders.lean
theorem grouped_eq_sum_permutations {L C Q : Type*}
    [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (A : Finset L) (q : Q) :
    groupedCount next gate accept A.card (multiplicity typeOf A) q =
      ∑ xs ∈ A.toList.permutations.toFinset,
        if allowedOrder typeOf gate A.card xs then
          accept (finishOrder typeOf next q xs) else 0 := by
  apply HDPermutation.grouped_eq_sum_permutations <;> assumption

-- Source: HDPermutation/Orders.lean
theorem finishOrder_column_apply {L R : Type*}
    (columnOf : L → R → Letter) (q : R → Memory) (xs : List L) (r : R) :
    finishOrder columnOf columnStep q xs r =
      run (q r) (xs.map (fun a => columnOf a r)) := by
  apply HDPermutation.finishOrder_column_apply <;> assumption

-- Source: HDPermutation/Orders.lean
theorem permuted_row_spec {L R : Type*}
    (columnOf : L → R → Letter) (xs : List L) (r : R) :
    finishOrder columnOf columnStep (fun _ => .clear) xs r = .seen ↔
      HasHD (degap (xs.map (fun a => columnOf a r))) := by
  apply HDPermutation.permuted_row_spec <;> assumption

-- Source: HDPermutation/Orders.lean
theorem grouped_stratified_total {L C S Q : Type*}
    [DecidableEq L] [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (typeOf : L → C) (classOf : C → S) (next : Q → C → Q)
    (schedule : ℕ → S) (A : Finset L) (q : Q)
    (hcounts : multiplicity (fun a => classOf (typeOf a)) A =
      scheduleMultiplicity schedule A.card) :
    groupedCount next (fun k c => scheduleGate schedule k (classOf c)) (fun _ => 1)
      A.card (multiplicity typeOf A) q =
        ∏ s, (multiplicity (fun a => classOf (typeOf a)) A s).factorial := by
  apply HDPermutation.grouped_stratified_total <;> assumption

-- Source: HDPermutation/Orders.lean
theorem stratified_permutations_card {L C S : Type*}
    [DecidableEq L] [Fintype S] [DecidableEq S]
    (typeOf : L → C) (classOf : C → S) (schedule : ℕ → S) (A : Finset L)
    (hcounts : multiplicity (fun a => classOf (typeOf a)) A =
      scheduleMultiplicity schedule A.card) :
    (A.toList.permutations.toFinset.filter fun xs =>
      allowedOrder typeOf (fun k c => scheduleGate schedule k (classOf c)) A.card xs).card =
        ∏ s, (multiplicity (fun a => classOf (typeOf a)) A s).factorial := by
  apply HDPermutation.stratified_permutations_card <;> assumption

-- Source: HDPermutation/Dynamic.lean
theorem state_box_card {C : Type*} [Fintype C] (m : C → ℕ) (r : ℕ) :
    Fintype.card (((c : C) → Fin (m c + 1)) × (Fin r → Memory)) =
      (∏ c, (m c + 1)) * 3 ^ r := by
  apply HDPermutation.state_box_card <;> assumption

-- Source: HDPermutation/Complexity.lean
theorem tagged_column_type_card {S : Type*} [Fintype S] (r : ℕ) :
    Fintype.card (S × (Fin r → Letter)) = Fintype.card S * 4 ^ r := by
  apply HDPermutation.tagged_column_type_card <;> assumption

-- Source: HDPermutation/Complexity.lean
theorem candidate_transition_card {C : Type*} [Fintype C] (m : C → ℕ) (r : ℕ) :
    Fintype.card (C × (((c : C) → Fin (m c + 1)) × (Fin r → Memory))) =
      Fintype.card C * ((∏ c, (m c + 1)) * 3 ^ r) := by
  apply HDPermutation.candidate_transition_card <;> assumption

-- Source: HDPermutation/Rank.lean
theorem rank_card_bound {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (k : ℕ) : (rejectionSet score k).card ≤ k := by
  apply HDPermutation.rank_card_bound <;> assumption

-- Source: HDPermutation/Rank.lean
theorem upperRank_positive {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (x : Ω) : 1 ≤ upperRank score x := by
  apply HDPermutation.upperRank_positive <;> assumption

-- Source: HDPermutation/Rank.lean
theorem stratified_likelihood_invariant {I C S : Type*} [Fintype I]
    (stratum : I → S) (law : S → C → ℝ) (word : I → C)
    (p : Equiv.Perm I) (hp : ∀ i, stratum (p i) = stratum i) :
    wordLikelihood stratum law (fun i => word (p i)) =
      wordLikelihood stratum law word := by
  apply HDPermutation.stratified_likelihood_invariant <;> assumption

-- Source: HDPermutation/Randomization.lean
theorem exact_group_probability_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hnorm : ∑ x, weight x = 1)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (k : ℕ) :
    rejectionMass weight (orbitScores statistic) k (1 : G) ≤
      (k : ℝ) / Fintype.card G := by
  apply HDPermutation.exact_group_probability_bound <;> assumption

-- Source: HDPermutation/Randomization.lean
theorem plus_one_rank_formula {G Ω B : Type*} [Group G] [MulAction G Ω]
    [LinearOrder B] (statistic : Ω → B) (b : ℕ) (z : Ω × (Fin b → G)) :
    upperRank (plusOneScores statistic b z) 0 =
      1 + (Finset.univ.filter fun j : Fin b =>
        statistic z.1 ≤ statistic (z.2 j • z.1)).card := by
  apply HDPermutation.plus_one_rank_formula <;> assumption

-- Source: HDPermutation/Randomization.lean
theorem monte_carlo_probability_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hnorm : ∑ x, weight x = 1)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (b k : ℕ) :
    rejectionMass (fun z : Ω × (Fin b → G) => weight z.1)
        (plusOneScores statistic b) k (0 : Fin (b + 1)) /
          ((Fintype.card G ^ b : ℕ) : ℝ) ≤
      (k : ℝ) / (b + 1 : ℕ) := by
  apply HDPermutation.monte_carlo_probability_bound <;> assumption

-- Source: HDPermutation/Graph.lean
theorem arcRow_h_iff {V : Type*} [DecidableEq V] (e : V × V) (v : V) :
    arcRow e v = .h ↔ v = e.1 := by
  apply HDPermutation.arcRow_h_iff <;> assumption

-- Source: HDPermutation/Graph.lean
theorem arcRow_d_iff {V : Type*} [DecidableEq V] (e : V × V)
    (hne : e.1 ≠ e.2) (v : V) : arcRow e v = .d ↔ v = e.2 := by
  apply HDPermutation.arcRow_d_iff <;> assumption

-- Source: HDPermutation/Graph.lean
theorem encoded_hit_iff {V : Type*} [DecidableEq V]
    (e : V × V) (hne : e.1 ≠ e.2) (w : List V) :
    run .clear (w.map (arcRow e)) = .seen ↔ e ∈ edgeList w := by
  apply HDPermutation.encoded_hit_iff <;> assumption

-- Source: HDPermutation/Graph.lean
theorem motifScore_eq {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2) (w : List V) :
    motifScore E w = (E ∩ (edgeList w).toFinset).card := by
  apply HDPermutation.motifScore_eq <;> assumption

-- Source: HDPermutation/Graph.lean
theorem motifScore_le {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (w : List V) (hw : w.Nodup) : motifScore E w ≤ w.length - 1 := by
  apply HDPermutation.motifScore_le <;> assumption

-- Source: HDPermutation/Graph.lean
theorem maximal_score_iff {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (w : List V) (hw : w.Nodup) :
    w.length - 1 ≤ motifScore E w ↔ HamiltonianOrder E w := by
  apply HDPermutation.maximal_score_iff <;> assumption

-- Source: HDPermutation/Graph.lean
theorem tailCount_eq_hamiltonian (n : ℕ)
    (E : Finset (Fin (n + 1) × Fin (n + 1)))
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) : tailCount n E n = hamiltonianCount n E := by
  apply HDPermutation.tailCount_eq_hamiltonian <;> assumption

end HDPermutationChallenge
