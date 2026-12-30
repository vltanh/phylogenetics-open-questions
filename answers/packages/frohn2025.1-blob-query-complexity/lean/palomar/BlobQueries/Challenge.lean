module

public import BlobQueries.ExpansionDefs
public import BlobQueries.AdversaryDefs
public import BlobQueries.CappedDefs
public import BlobQueries.DoubleDefs
public import BlobQueries.OracleDefs
public import BlobQueries.SampleDefs
public import BlobQueries.TableDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace BlobQueriesChallenge
open BlobQueries BlobQueries.Consensus BlobQueries.Network BlobQueries.Network.Hard MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology

theorem barrier_of_meet {V : Type} [DecidableEq V] {G : DAG V} {S T : V → Prop}
    [Fintype V] (ht : ∃ w, T w)
    (hr : ∀ w, T w → Accessible G S w)
    (hm : ∀ x y, T x → T y → Meet G S x y) : Barrier G S T := by
  sorry

theorem arms_meet {α V : Type} [DecidableEq V] {N : Model α V} {u v : V} {P Q P' Q' : Finset V} {A B : Finset α}
    {a b c d : α} (hsep : Separated N A B)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B)
    (p : Walk N.toDAG u (N.taxon a) P) (q : Walk N.toDAG u (N.taxon b) Q)
    (p' : Walk N.toDAG v (N.taxon c) P') (q' : Walk N.toDAG v (N.taxon d) Q')
    (hdp : Disjoint P P') (hdq : Disjoint Q Q') : False := by
  sorry

theorem common_controls {α V : Type} [DecidableEq V] {N : Model α V} {A : Finset α} [Fintype V]
    [DecidableEq α] {Y : Finset α} (h : N.Common Y A) :
    (∃ v, Controls N A (Y \ A) v) ∨ ∃ v, Controls N (Y \ A) A v := by
  sorry

theorem controls_split {α V : Type} [DecidableEq V] {N : Model α V} {v : V} {A Y : Finset α} [DecidableEq α]
    (h : Controls N A (Y \ A) v) (hs : A ⊆ Y) (ha : A.Nonempty)
    (hb : (Y \ A).Nonempty) : N.Split Y A := by
  sorry

theorem split_iff_common {α V : Type} [DecidableEq V] [DecidableEq α]
    [Fintype V] (N : Model α V) (Y A : Finset α) :
    N.Split Y A ↔ N.Common Y A := by
  sorry

theorem cut_iff_anchors {α H : Type} [DecidableEq α] {Y A : Finset α}
    {a b : α} (F : H → Consensus.Tree α) (hA : A ⊆ Y)
    (ha : a ∈ A) (hb : b ∈ Y \ A) :
    Cut F Y A ↔ ∀ c ∈ A, c ≠ a → ∀ d ∈ Y \ A, d ≠ b → Quartet F a c b d := by
  sorry

theorem branches_fan {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Y A : Finset α} {r : α}
    [Nonempty H] (hr : r ∈ Y) (ha : A ∈ pivots r (consensus F Y)) :
    Fan F Y (branches Y (consensus F Y) A) := by
  sorry

theorem cut_as_branch {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Y B : Finset α} {r : α}
    (hr : r ∈ Y) (hc : Cut F Y B) (hb : 2 ≤ B.card) :
    ∃ A ∈ pivots r (consensus F Y), Y \ B ∈ branches Y (consensus F Y) A := by
  sorry

theorem degree_budget {α H : Type} [DecidableEq α] {Y : Finset α} {r : α}
    [Nonempty H] (F : H → Consensus.Tree α) (hr : r ∈ Y) (hk : 2 ≤ Y.card) :
    ∑ A ∈ pivots r (consensus F Y), ((branches Y (consensus F Y) A).card - 2) ≤
      Y.card - 2 := by
  sorry

theorem fan_test_iff {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Y i j : Finset α} {P : Finset (Finset α)} {x : α} [Policy α]
    (pf : Fan F Y P) (hx : x ∉ Y) (r : α)
    (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j) :
    enlarged F Y x i ↔
      ∀ k ∈ P, k ≠ i → k ≠ j → Quartet F x (rep r i) (rep r j) (rep r k) := by
  sorry

theorem winner_spec {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Y : Finset α} {P : Finset (Finset α)} {x : α} {O : QuartetRequest α → Answer} [Policy α]
    (pf : Fan F Y P) (hx : x ∉ Y) (ho : Exact F O) (r : α) :
    let R := evalOracle O (winner x r P)
    (∀ i, i ∈ R.value ↔ i ∈ P ∧ enlarged F Y x i) ∧
      (∀ q ∈ R.queries, q.Valid) ∧ 2 * R.queries.length ≤ 3 * (P.card - 2) := by
  sorry

theorem addLeaf_spec {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Y : Finset α} {r x : α} {O : QuartetRequest α → Answer}
    [Policy α] [Nonempty H] (hx : x ∉ Y) (hr : r ∈ Y) (hk : 2 ≤ Y.card)
    (ho : Exact F O) :
    let R := evalOracle O (addLeaf x r Y (consensus F Y))
    R.value = consensus F (insert x Y) ∧
      (∀ q ∈ R.queries, q.Valid) ∧ 2 * R.queries.length ≤ 3 * (Y.card - 2) := by
  sorry

theorem reconstruct_spec {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {O : QuartetRequest α → Answer} [Policy α]
    [Nonempty H] (ho : Exact F O) (r s : α) (xs : List α)
    (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle O (reconstruct r s xs)
    R.value = consensus F (r :: s :: xs).toFinset ∧
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ budget (xs.length + 2) := by
  sorry

theorem recover_network {α V : Type} [DecidableEq V] [DecidableEq α] [Fintype α] [Fintype V] {N : Model α V} {O : QuartetRequest α → Answer}
    [Policy α] (ho : N.Honest O) (r s : α) (xs : List α)
    (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle O (reconstruct r s xs)
    (∀ A, A ∈ R.value ↔ N.Split (r :: s :: xs).toFinset A) ∧
    (∀ q ∈ R.queries, q.Valid) ∧
    R.queries.length ≤ budget (xs.length + 2) := by
  sorry

theorem network_queries {α V : Type} [DecidableEq V] [DecidableEq α] [Fintype α] [Fintype V]
    [Policy α] (N : Model α V) (r s : α) (xs : List α)
    (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle N.oracle (reconstruct r s xs)
    R.value = N.sides (r :: s :: xs).toFinset ∧
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ (xs.length - 1) * (3 * xs.length - 1) / 4 := by
  sorry

theorem other_branch_stays {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Y i j : Finset α} {P : Finset (Finset α)} {x : α}
    (pf : Fan F Y P) (hx : x ∉ Y)
    (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j) (hw : enlarged F Y x i) :
    Cut F (insert x Y) j := by
  sorry

theorem evalOracle_replay {κ α : Type} (reference observed : κ → Answer)
    (program : OracleProgram κ α) :
    (∀ q ∈ (evalOracle reference program).queries, observed q = reference q) →
    evalOracle observed program = evalOracle reference program := by
  sorry

theorem oracle_failure_mass_le_product {Ω κ α : Type} [Fintype Ω] [DecidableEq α]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (reference : κ → Answer) (observed : Ω → κ → Answer)
    (program : OracleProgram κ α) (bound : ℝ)
    (hbound : ∀ q ∈ (evalOracle reference program).queries,
      eventMass weight (fun ω => decide (observed ω q ≠ reference q)) ≤ bound) :
    eventMass weight (fun ω => decide ((evalOracle (observed ω) program).value ≠
      (evalOracle reference program).value)) ≤
      ((evalOracle reference program).queries.length : ℝ) * bound := by
  sorry

theorem pair_cover_bound {α : Type} [DecidableEq α]
    {β : Type} (X : Finset α)
    (program : OracleProgram (QuartetRequest α) β) (O : QuartetRequest α → Answer)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ O' : QuartetRequest α → Answer,
      (evalOracle O' program).value ≠ (evalOracle O program).value ∧
        ∀ q, O' q ≠ O q → a ∈ [q.a,q.b,q.c,q.d] ∧ b ∈ [q.a,q.b,q.c,q.d]) :
    X.card * X.card - X.card ≤ 12 * (evalOracle O program).queries.length := by
  sorry

theorem lower_network {n : ℕ}
    (hn : 4 ≤ n)
    (p : OracleProgram (QuartetRequest (Fin n)) (Finset (Finset (Fin n))))
    (hc : ∀ (N : Model (Fin n) (Vertex n)) (O : QuartetRequest (Fin n) → Answer),
      N.Honest O → (evalOracle O p).value = N.sides Finset.univ) :
    (∃ N : Model (Fin n) (Vertex n), N.Honest (fun _ => .unresolved)) ∧
    n * n - n ≤ 12 * (evalOracle (fun _ => .unresolved) p).queries.length := by
  sorry

theorem tournament_certificate {α : Type} (query : α → α → α → Answer)
    (xs : List α) (target : α) (hquery : Responsive query target)
    (hnd : xs.Nodup) (htarget : target ∈ xs) :
    target ∈ (reduce query xs.length xs).survivors ∧
    (reduce query xs.length xs).survivors.length ≤ 2 ∧
    (reduce query xs.length xs).calls ≤ xs.length := by
  sorry

theorem responsive_of_cut {α : Type} (query : α → α → α → Answer) (target : α)
    (hcyclic : ∀ a b c, query b c a = rotate (query a b c))
    (hcut : ∀ b c, target ≠ b → target ≠ c → b ≠ c → query target b c = .first) :
    Responsive query target := by
  sorry

theorem programTournament_execution {β κ : Type} (oracle : κ → Answer)
    (request : β → β → β → κ) (fuel : Nat) (xs : List β) :
    (evalOracle oracle (programTournament request fuel xs)).value =
        (reduce (fun a b c => oracle (request a b c)) fuel xs).survivors ∧
      (evalOracle oracle (programTournament request fuel xs)).queries.length =
        (reduce (fun a b c => oracle (request a b c)) fuel xs).calls := by
  sorry

theorem compressed_test_iff {α : Type} (Q : α → Prop) (A : α → Prop)
    (rep : α → α) (anchor : α)
    (hside : ∀ z, A z → A (rep z))
    (hautomatic : ∀ z, A z → z ≠ anchor → rep z = anchor → Q z)
    (hsubstitute : ∀ z, A z → rep z ≠ anchor → (Q z ↔ Q (rep z))) :
    (∀ z, A z → z ≠ anchor → Q z) ↔
      (∀ z, A z → rep z ≠ anchor → Q (rep z)) := by
  sorry

theorem quartetSideTests_length {τ : Type} (x a b : τ) (as bs : List τ) :
    (quartetSideTests x a b as bs).awaySide.length +
      (quartetSideTests x a b as bs).pivotSide.length + 2 =
      (a :: as).length + (b :: bs).length := by
  sorry

theorem quartetSideTests_valid {τ : Type} (x a b : τ) (as bs : List τ)
    (hsides : ((a :: as) ++ (b :: bs)).Nodup)
    (hnew : x ∉ (a :: as) ++ (b :: bs)) :
    (∀ q ∈ (quartetSideTests x a b as bs).awaySide, q.Valid) ∧
    (∀ q ∈ (quartetSideTests x a b as bs).pivotSide, q.Valid) := by
  sorry

theorem compressed_size_contraction (old next : Nat)
    (hlarge : 4 ≤ old) (hhalf : 2 * next ≤ old + 2) :
    4 * next ≤ 3 * old := by
  sorry

theorem compressed_localStep_sound {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hresponsive : ∀ s, Valid s → ∀ b ∈ I.branches s,
      exceptional (I.classify s b) = true → Responsive (I.query s) b)
    (haway : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .away →
      Valid (I.child s b) ∧ 4 * size (I.child s b) ≤ 3 * size s)
    (hstrong : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .strong →
      Correct (I.strongAnswer s b))
    (hpivot : ∀ s, Valid s →
      (∀ b ∈ I.branches s, exceptional (I.classify s b) = false) →
      Correct (I.pivotAnswer s)) :
    LinearStepSound (localStep I) Valid Correct size := by
  sorry

theorem linear_search {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound (localStep I) Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (hdegree : ∀ s, Valid s → (I.branches s).length ≤ size s)
    (s : σ) (hs : Valid s) :
    (∃ answer, (run (localStep I) (size s + 1) s).answer = some answer ∧
      Correct answer) ∧
    runCost (localStep I)
      (fun t => (reduce (I.query t) (I.branches t).length (I.branches t)).calls +
        (reduce (I.query t) (I.branches t).length (I.branches t)).survivors.length * size t)
      (size s + 1) s ≤ 12 * size s := by
  sorry

theorem counted_linear_search {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound (localStep (abstractInterface I oracle)) Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (hdegree : ∀ s, Valid s → (I.branches s).length ≤ size s)
    (htests : ∀ s, Valid s → ∀ b ∈ I.branches s,
      (I.tests s b).awaySide.length + (I.tests s b).pivotSide.length ≤ size s)
    (s : σ) (hs : Valid s) :
    (∃ answer, (evalOracle oracle (programRun I (size s + 1) s)).value.answer =
      some answer ∧ Correct answer) ∧
    (evalOracle oracle (programRun I (size s + 1) s)).queries.length ≤ 12 * size s := by
  sorry

theorem programExpansion_budget {ε κ : Type} (oracle : κ → Answer)
    (plan : ExpansionPlan ε κ) (n : Nat)
    (hroot : expansionLoad plan ≤ n) (hloads : ExpansionLoads n plan) :
    (evalOracle oracle (programExpansion plan)).queries.length ≤
      n * ((evalOracle oracle (programExpansion plan)).value.length + 1) := by
  sorry

theorem ledger_conservation {before after : Nat} {removed : List Nat}
    (h : Ledger before after removed) :
    after + removed.sum ≤ before + removed.length := by
  sorry

theorem quadratic_reconstruction_budget (n after : Nat) (stages : List Stage)
    (hstage : ∀ s ∈ stages, StageBound n s)
    (hledger : Ledger 0 after (removedEdges stages))
    (hcount : stages.length ≤ n) : totalCalls stages ≤ 14 * n * n := by
  sorry

theorem reconstruction_potential {γ ι κ : Type}
    (insert : γ → ι → OracleProgram κ (InsertionResult γ)) (oracle : κ → Answer)
    (Valid : List ι → γ → Prop) (edges : γ → Nat) (n : Nat)
    (hstep : ∀ item rest state, Valid (item :: rest) state →
      let result := evalOracle oracle (insert state item)
      Valid rest result.value.state ∧
      edges result.value.state + result.value.removed ≤ edges state + 1 ∧
      result.queries.length ≤ 13 * n + n * result.value.removed)
    (items : List ι) (state : γ) (hvalid : Valid items state) :
    Valid [] (evalOracle oracle (programReconstruct insert items state)).value ∧
      (evalOracle oracle (programReconstruct insert items state)).queries.length +
        n * edges (evalOracle oracle (programReconstruct insert items state)).value ≤
      14 * n * items.length + n * edges state := by
  sorry

theorem concrete_reconstruction_budget {σ β ρ κ ε γ ι : Type}
    (I : QueryInterface σ β ρ κ) (oracle : κ → Answer)
    (size : σ → Nat) (prepare : γ → ι → σ)
    (expand : γ → ι → ρ → ExpansionPlan ε κ)
    (update : γ → ι → ρ → List ε → γ)
    (Valid : List ι → γ → Prop) (SearchValid : γ → ι → σ → Prop)
    (Correct : γ → ι → ρ → Prop) (edges : γ → Nat) (n : Nat)
    (hstart : ∀ item rest state, Valid (item :: rest) state →
      SearchValid state item (prepare state item) ∧ size (prepare state item) ≤ n)
    (hsound : ∀ state item,
      LinearStepSound (localStep (abstractInterface I oracle))
        (SearchValid state item) (Correct state item) size)
    (hpositive : ∀ state item s, SearchValid state item s → 0 < size s)
    (hdegree : ∀ state item s, SearchValid state item s → (I.branches s).length ≤ size s)
    (htests : ∀ state item s, SearchValid state item s → ∀ b ∈ I.branches s,
      (I.tests s b).awaySide.length + (I.tests s b).pivotSide.length ≤ size s)
    (hroot : ∀ state item location, Correct state item location →
      expansionLoad (expand state item location) ≤ n)
    (hloads : ∀ state item location, Correct state item location →
      ExpansionLoads n (expand state item location))
    (hupdate : ∀ item rest state, Valid (item :: rest) state →
      ∀ location, Correct state item location →
      let removed := (evalOracle oracle (programExpansion (expand state item location))).value
      Valid rest (update state item location removed) ∧
        edges (update state item location removed) + removed.length ≤ edges state + 1)
    (items : List ι) (state : γ) (hvalid : Valid items state)
    (hcount : items.length ≤ n) (hinitial : edges state = 0) :
    Valid [] (evalOracle oracle
      (programReconstruction I size prepare expand update items state)).value ∧
    (evalOracle oracle
      (programReconstruction I size prepare expand update items state)).queries.length ≤ 14 * n * n := by
  sorry

theorem pattern (p : ConcordanceFactors) :
    (exactCF p = .first ↔ p 1 = p 2 ∧ p 0 ≠ p 1) ∧
    (exactCF p = .second ↔ p 0 = p 2 ∧ p 0 ≠ p 1) ∧
    (exactCF p = .third ↔ p 0 = p 1 ∧ p 0 ≠ p 2) := by
  sorry

theorem four_point {α H : Type} [DecidableEq α] {Y : Finset α} {a b c d : α}
    [Nonempty H] (F : H → Consensus.Tree α) (ha : a ∈ Y) (hb : b ∈ Y)
    (hc : c ∈ Y) (hd : d ∈ Y) :
    entry (distance (consensus F Y)) a b c d = true ↔ BlobQuartet (consensus F Y) a b c d := by
  sorry

theorem exact_table {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α}
    [Policy α] [Nonempty H] {p : QuartetRequest α → ConcordanceFactors}
    (hp : Strict F p) (r s : α) (xs : List α) (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle (fun q => exactCF (p q)) (reconstruct r s xs)
    let X := (r :: s :: xs).toFinset
    R.queries.length ≤ budget (xs.length + 2) ∧
      ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
        entry (distance R.value) a b c d = true ↔ BlobQuartet (consensus F X) a b c d := by
  sorry

theorem thresholdCF_quarter_margin (p observed : ConcordanceFactors)
    (margin : ℝ) (hsep : CFSeparated margin p)
    (herr : ∀ i, |observed i - p i| < margin / 4) :
    thresholdCF (margin / 2) observed = exactCF p := by
  sorry

theorem cf_program_replay {κ α : Type} (program : OracleProgram κ α)
    (trueCF observedCF : κ → ConcordanceFactors) (margin : ℝ)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (herr : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      ∀ i, |observedCF q i - trueCF q i| < margin / 4) :
    evalOracle (fun q => thresholdCF (margin / 2) (observedCF q)) program =
      evalOracle (fun q => exactCF (trueCF q)) program := by
  sorry

theorem limitProgram_queries {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α) :
    (evalOracle oracle (limitProgram budget program)).queries.length ≤ budget := by
  sorry

theorem limitProgram_exact {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle oracle program).queries.length ≤ budget) :
    evalOracle oracle (limitProgram budget program) =
      ⟨some (evalOracle oracle program).value, (evalOracle oracle program).queries⟩ := by
  sorry

theorem limitProgram_error_on_reference_trace {κ α : Type}
    (reference observed : κ → Answer) (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle reference program).queries.length ≤ budget)
    (hbad : (evalOracle observed (limitProgram budget program)).value ≠
      some (evalOracle reference program).value) :
    ∃ q ∈ (evalOracle reference program).queries, observed q ≠ reference q := by
  sorry

theorem guard_bounds {α : Type} [DecidableEq α]
    {β : Type} (O : QuartetRequest α → Answer)
    (k : ℕ) (program : OracleProgram (QuartetRequest α) β) :
    let R := evalOracle O (guarded k program)
    (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ k := by
  sorry

theorem guard_exact {α : Type} [DecidableEq α]
    {β : Type} (O : QuartetRequest α → Answer)
    (k : ℕ) (program : OracleProgram (QuartetRequest α) β)
    (hvalid : ∀ q ∈ (evalOracle O program).queries, q.Valid)
    (hbound : (evalOracle O program).queries.length ≤ k) :
    evalOracle O (guarded k program) =
      ⟨some (evalOracle O program).value, (evalOracle O program).queries⟩ := by
  sorry

theorem exactCF_tree {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α}
    [Policy α] [Nonempty H] {p : QuartetRequest α → ConcordanceFactors}
    (hp : Strict F p) (r s : α) (xs : List α) (hnd : (r :: s :: xs).Nodup) :
    evalOracle (fun q => exactCF (p q)) (estimate r s xs) =
      ⟨some (consensus F (r :: s :: xs).toFinset), reference p r s xs⟩ ∧
      (reference p r s xs).length ≤ budget (xs.length + 2) := by
  sorry

theorem bounded_average_two_sided {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Fin M → Ω → ℝ) (p : ℝ)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = p)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i, X i ω) / (M : ℝ) - p|} ≤
      2 * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  sorry

theorem cf_uniform_concentration {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Q → Fin 3 → Fin M → Ω → ℝ) (p : Q → Fin 3 → ℝ)
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = p q j)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ q j, ε ≤ |(∑ i, X q j i ω) / (M : ℝ) - p q j|} ≤
      (6 * (Fintype.card Q : ℝ)) * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  sorry

theorem cf_reconstruction_failure_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (margin error threshold : ℝ) (herror : 0 ≤ error)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hlow : 2 * error ≤ threshold) (hhigh : threshold + 2 * error ≤ margin)
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    μ.real {ω | (evalOracle (fun q => thresholdCF threshold (empiricalCF X ω q))
      program).value ≠ (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (6 * ((evalOracle (fun q => exactCF (trueCF q)) program).queries.length : ℝ)) *
        Real.exp (-2 * (M : ℝ) * error ^ 2) := by
  sorry

theorem cf_reconstruction_quadratic_failure_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (n : ℕ) (margin : ℝ) (hmargin : 0 < margin)
    (hqueries : (evalOracle (fun q => exactCF (trueCF q)) program).queries.length ≤ 14 * n ^ 2)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    μ.real {ω | (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      program).value ≠ (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (84 * (n : ℝ) ^ 2) * Real.exp (-(M : ℝ) * margin ^ 2 / 8) := by
  sorry

theorem cf_capped_reconstruction_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (n : ℕ) (margin : ℝ) (hmargin : 0 < margin)
    (hqueries : (evalOracle (fun q => exactCF (trueCF q)) program).queries.length ≤ 14 * n ^ 2)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    (∀ ω, (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      (limitProgram (14 * n ^ 2) program)).queries.length ≤ 14 * n ^ 2) ∧
    μ.real {ω | (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      (limitProgram (14 * n ^ 2) program)).value ≠
        some (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (84 * (n : ℝ) ^ 2) * Real.exp (-(M : ℝ) * margin ^ 2 / 8) := by
  sorry

theorem sample_bound {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : QuartetRequest α → ConcordanceFactors} {r s : α} {xs : List α} {M : ℕ} {X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ}
    [Policy α] [Nonempty H] (hp : Strict F p) (hnd : (r :: s :: xs).Nodup)
    (hM : 0 < M) (hobs : Observations μ p (reference p r s xs) X)
    (γ ε τ : ℝ) (hε : 0 ≤ ε)
    (hsep : ∀ q ∈ reference p r s xs, CFSeparated γ (p q))
    (hlow : 2 * ε ≤ τ) (hhigh : τ + 2 * ε ≤ γ) :
    risk μ F r s xs X τ ≤ 6 * ((reference p r s xs).length : ℝ) *
      Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  sorry

theorem empirical_tree {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : QuartetRequest α → ConcordanceFactors} {r s : α} {xs : List α} {M : ℕ} {X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ}
    [Policy α] [Nonempty H] (hp : Strict F p) (hnd : (r :: s :: xs).Nodup)
    (hM : 0 < M) (hobs : Observations μ p (reference p r s xs) X)
    (γ : ℝ) (hγ : 0 < γ) (hsep : ∀ q ∈ reference p r s xs, CFSeparated γ (p q)) :
    (∀ O : QuartetRequest α → Answer,
      let R := evalOracle O (estimate r s xs)
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ budget (xs.length + 2)) ∧
    risk μ F r s xs X (γ / 2) ≤
      6 * (budget (xs.length + 2) : ℝ) * Real.exp (-(M : ℝ) * γ ^ 2 / 8) := by
  sorry

theorem empirical_network {α V : Type} [DecidableEq V] [DecidableEq α] [Fintype α] [Fintype V] {N : Model α V} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Policy α] {p : QuartetRequest α → ConcordanceFactors}
    (ho : N.Honest (fun q => exactCF (p q))) (r s : α) (xs : List α) (hnd : (r :: s :: xs).Nodup)
    {M : ℕ} (hM : 0 < M) (X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ)
    (hobs : Observations μ p (reference p r s xs) X)
    (γ : ℝ) (hγ : 0 < γ) (hsep : ∀ q ∈ reference p r s xs, CFSeparated γ (p q)) :
    let run := fun ω => evalOracle
      (fun q => thresholdCF (γ / 2) (empiricalCF X ω q)) (estimate r s xs)
    (∀ ω, (∀ q ∈ (run ω).queries, q.Valid) ∧
      (run ω).queries.length ≤ budget (xs.length + 2)) ∧
    μ.real {ω | (run ω).value ≠ some (N.sides (r :: s :: xs).toFinset)} ≤
      6 * (budget (xs.length + 2) : ℝ) * Real.exp (-(M : ℝ) * γ ^ 2 / 8) := by
  sorry

theorem consistent {α H : Type} [DecidableEq α] {F : H → Consensus.Tree α} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : QuartetRequest α → ConcordanceFactors} {r s : α} {xs : List α}
    [Policy α] [Nonempty H] (hp : Strict F p) (hnd : (r :: s :: xs).Nodup)
    (data : (m : ℕ) → QuartetRequest α → Fin 3 → Fin m → Ω → ℝ)
    (hobs : ∀ m > 0, Observations μ p (reference p r s xs) (data m)) :
    Tendsto (fun m => risk μ F r s xs (data m) (threshold m)) atTop (𝓝 0) := by
  sorry

end BlobQueriesChallenge
