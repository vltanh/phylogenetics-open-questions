module

public import BlobQueries.Main
public import BlobQueries.Expansion
public import BlobQueries.Capped
public import BlobQueries.CFDecoder
public import BlobQueries.WeightedReplay
public import BlobQueries.Concentration
public import BlobQueries.StatisticalReconstruction

@[expose] public section

noncomputable section

namespace BlobQueriesChallenge

open BlobQueries MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem tournament_certificate {α : Type} (query : α → α → α → Answer)
    (xs : List α) (target : α) (hquery : Responsive query target)
    (hnd : xs.Nodup) (htarget : target ∈ xs) :
    target ∈ (reduce query xs.length xs).survivors ∧
    (reduce query xs.length xs).survivors.length ≤ 2 ∧
    (reduce query xs.length xs).calls ≤ xs.length := by
  exact BlobQueries.tournament_certificate query xs target hquery hnd htarget

theorem responsive_of_cut {α : Type} (query : α → α → α → Answer) (target : α)
    (hcyclic : ∀ a b c, query b c a = rotate (query a b c))
    (hcut : ∀ b c, target ≠ b → target ≠ c → b ≠ c → query target b c = .first) :
    Responsive query target := by
  exact BlobQueries.responsive_of_cut query target hcyclic hcut

theorem compressed_test_iff {α : Type} (Q : α → Prop) (A : α → Prop)
    (rep : α → α) (anchor : α)
    (hside : ∀ z, A z → A (rep z))
    (hautomatic : ∀ z, A z → z ≠ anchor → rep z = anchor → Q z)
    (hsubstitute : ∀ z, A z → rep z ≠ anchor → (Q z ↔ Q (rep z))) :
    (∀ z, A z → z ≠ anchor → Q z) ↔
      (∀ z, A z → rep z ≠ anchor → Q (rep z)) := by
  exact BlobQueries.compressed_test_iff Q A rep anchor hside hautomatic hsubstitute

theorem compressed_size_contraction (old next : Nat)
    (hlarge : 4 ≤ old) (hhalf : 2 * next ≤ old + 2) :
    4 * next ≤ 3 * old := by
  exact BlobQueries.compressed_size_contraction old next hlarge hhalf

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
  exact BlobQueries.compressed_localStep_sound I Valid Correct size hresponsive haway hstrong hpivot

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
  exact BlobQueries.linear_search I Valid Correct size hsound hpositive hdegree s hs

theorem ledger_conservation {before after : Nat} {removed : List Nat}
    (h : Ledger before after removed) :
    after + removed.sum ≤ before + removed.length := by
  exact BlobQueries.ledger_conservation h

theorem quadratic_reconstruction_budget (n after : Nat) (stages : List Stage)
    (hstage : ∀ s ∈ stages, StageBound n s)
    (hledger : Ledger 0 after (removedEdges stages))
    (hcount : stages.length ≤ n) : totalCalls stages ≤ 14 * n * n := by
  exact BlobQueries.quadratic_reconstruction_budget n after stages hstage hledger hcount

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
  exact BlobQueries.counted_linear_search I oracle Valid Correct size hsound hpositive hdegree htests s hs

theorem programExpansion_budget {ε κ : Type} (oracle : κ → Answer)
    (plan : ExpansionPlan ε κ) (n : Nat)
    (hroot : expansionLoad plan ≤ n) (hloads : ExpansionLoads n plan) :
    (evalOracle oracle (programExpansion plan)).queries.length ≤
      n * ((evalOracle oracle (programExpansion plan)).value.length + 1) := by
  exact BlobQueries.programExpansion_budget oracle plan n hroot hloads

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
  exact BlobQueries.concrete_reconstruction_budget I oracle size prepare expand update Valid SearchValid Correct edges n hstart hsound hpositive hdegree htests hroot hloads hupdate items state hvalid hcount hinitial

theorem evalOracle_replay {κ α : Type} (reference observed : κ → Answer)
    (program : OracleProgram κ α) :
    (∀ q ∈ (evalOracle reference program).queries, observed q = reference q) →
    evalOracle observed program = evalOracle reference program := by
  exact BlobQueries.evalOracle_replay reference observed program

theorem thresholdCF_quarter_margin (p observed : ConcordanceFactors)
    (margin : ℝ) (hsep : CFSeparated margin p)
    (herr : ∀ i, |observed i - p i| < margin / 4) :
    thresholdCF (margin / 2) observed = exactCF p := by
  exact BlobQueries.thresholdCF_quarter_margin p observed margin hsep herr

theorem cf_program_replay {κ α : Type} (program : OracleProgram κ α)
    (trueCF observedCF : κ → ConcordanceFactors) (margin : ℝ)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (herr : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      ∀ i, |observedCF q i - trueCF q i| < margin / 4) :
    evalOracle (fun q => thresholdCF (margin / 2) (observedCF q)) program =
      evalOracle (fun q => exactCF (trueCF q)) program := by
  exact BlobQueries.cf_program_replay program trueCF observedCF margin hsep herr

theorem oracle_failure_mass_le_product {Ω κ α : Type} [Fintype Ω] [DecidableEq α]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (reference : κ → Answer) (observed : Ω → κ → Answer)
    (program : OracleProgram κ α) (bound : ℝ)
    (hbound : ∀ q ∈ (evalOracle reference program).queries,
      eventMass weight (fun ω => decide (observed ω q ≠ reference q)) ≤ bound) :
    eventMass weight (fun ω => decide ((evalOracle (observed ω) program).value ≠
      (evalOracle reference program).value)) ≤
      ((evalOracle reference program).queries.length : ℝ) * bound := by
  exact BlobQueries.oracle_failure_mass_le_product weight hw reference observed program bound hbound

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
  exact BlobQueries.bounded_average_two_sided hM X p hindep hmeas hbounded hmean hε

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
  exact BlobQueries.cf_uniform_concentration hM X p hindep hmeas hbounded hmean hε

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
  exact BlobQueries.cf_reconstruction_failure_bound hM program trueCF X margin error threshold herror hsep hlow hhigh hindep hmeas hbounded hmean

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
  exact BlobQueries.cf_reconstruction_quadratic_failure_bound hM program trueCF X n margin hmargin hqueries hsep hindep hmeas hbounded hmean

theorem limitProgram_queries {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α) :
    (evalOracle oracle (limitProgram budget program)).queries.length ≤ budget := by
  exact BlobQueries.limitProgram_queries oracle budget program

theorem limitProgram_exact {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle oracle program).queries.length ≤ budget) :
    evalOracle oracle (limitProgram budget program) =
      ⟨some (evalOracle oracle program).value, (evalOracle oracle program).queries⟩ := by
  exact BlobQueries.limitProgram_exact oracle budget program hbound

theorem limitProgram_error_on_reference_trace {κ α : Type}
    (reference observed : κ → Answer) (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle reference program).queries.length ≤ budget)
    (hbad : (evalOracle observed (limitProgram budget program)).value ≠
      some (evalOracle reference program).value) :
    ∃ q ∈ (evalOracle reference program).queries, observed q ≠ reference q := by
  exact BlobQueries.limitProgram_error_on_reference_trace reference observed budget program hbound hbad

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
  exact BlobQueries.cf_capped_reconstruction_bound hM program trueCF X n margin hmargin hqueries hsep hindep hmeas hbounded hmean

end BlobQueriesChallenge
