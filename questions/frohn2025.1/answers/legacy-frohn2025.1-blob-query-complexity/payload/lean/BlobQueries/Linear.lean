module

public import BlobQueries.Search
public import BlobQueries.Compression
public import BlobQueries.Amortization

@[expose] public section

namespace BlobQueries

/-- The same local algorithm is sound for compressed, leaf-weighted states.
Only the contraction guarantee differs from uncompressed centroid search. -/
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
  intro s hs
  cases hfind : (reduce (I.query s) (I.branches s).length (I.branches s)).survivors.find?
      (fun b => exceptional (I.classify s b)) with
  | none =>
    simp only [localStep, hfind]
    exact hpivot s hs (none_exceptional (I.query s) (I.branches s)
      (fun b => exceptional (I.classify s b)) (I.branches_nodup s)
      (hresponsive s hs) hfind)
  | some b =>
    have hin := reduce_subset (I.query s) (I.branches s).length (I.branches s) b
      (List.mem_of_find?_eq_some hfind)
    have hexc := List.find?_some hfind
    cases hclass : I.classify s b with
    | away => simpa only [localStep, hfind, hclass] using haway s hs b hin hclass
    | strong => simpa only [localStep, hfind, hclass] using hstrong s hs b hin hclass
    | other => simp [hclass, exceptional] at hexc

theorem compressed_run_complete {σ ρ : Type} (step : σ → Step σ ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound step Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (fuel : Nat) (s : σ) (hs : Valid s) (hsize : size s < fuel) :
    ∃ answer, (run step fuel s).answer = some answer ∧ Correct answer := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have h := hsound s hs
    have hp := hpositive s hs
    cases hstep : step s with
    | done answer =>
      exact ⟨answer, by simp [run, hstep], by simpa [hstep] using h⟩
    | more t =>
      have ht : Valid t ∧ 4 * size t ≤ 3 * size s := by simpa [hstep] using h
      have hsmall : size t < fuel := by omega
      obtain ⟨answer, hanswer, hcorrect⟩ := ih t ht.1 hsmall
      exact ⟨answer, by simpa [run, hstep] using hanswer, hcorrect⟩

/-- A linear potential, rather than a per-level uniform charge, removes
the logarithm: `3 size + 12 nextSize ≤ 12 size`. -/
theorem compressed_runCost {σ ρ : Type} (step : σ → Step σ ρ) (cost : σ → Nat)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound step Valid Correct size)
    (hcost : ∀ s, Valid s → cost s ≤ 3 * size s)
    (fuel : Nat) (s : σ) (hs : Valid s) :
    runCost step cost fuel s ≤ 12 * size s := by
  induction fuel generalizing s with
  | zero => simp [runCost]
  | succ fuel ih =>
    have h := hsound s hs
    have hc := hcost s hs
    cases he : step s with
    | done a => simp only [runCost, he]; omega
    | more t =>
      have ht : Valid t ∧ 4 * size t ≤ 3 * size s := by simpa [he] using h
      have hb := ih t ht.1
      simp only [runCost, he]
      omega

/-- Correct search with at most `12 * size s` quarnet calls, from the
explicit compressed-oracle contracts. -/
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
  constructor
  · exact compressed_run_complete _ _ _ _ hsound hpositive _ s hs (by omega)
  · apply compressed_runCost _ _ _ _ _ hsound
    · intro t ht
      exact local_query_budget (I.query t) (I.branches t) (size t) (hdegree t ht)
    · exact hs

/-- The quadratic total after adding the expansion work and charging each
weak internal edge only when it is contracted. -/
theorem quadratic_query_budget (n after : Nat) (removed : List Nat)
    (hledger : Ledger 0 after removed) (hcount : removed.length ≤ n) :
    totalBudget n 4 removed ≤ 14 * n * n := by
  have h := amortized_query_budget n 4 after removed hledger hcount
  have heq : n * n * (3 * 4 + 2) = 14 * n * n := by
    change n * n * 14 = 14 * n * n
    ac_rfl
  exact heq ▸ h

theorem stage_accounting (n : Nat) (stages : List Stage)
    (hstage : ∀ s ∈ stages, StageBound n s) :
    totalCalls stages ≤ totalBudget n 4 (removedEdges stages) := by
  induction stages with
  | nil => simp [totalCalls, removedEdges, totalBudget]
  | cons s rest ih =>
    have hs := hstage s (by simp)
    have hr := ih (fun t ht => hstage t (by simp [ht]))
    simp only [StageBound, Nat.mul_add, Nat.mul_one] at hs
    simp only [totalCalls, removedEdges, List.map_cons, List.sum_cons,
      totalBudget] at hr ⊢
    omega

/-- Total calls of every insertion sequence satisfying the verified search
bound, the one-sided expansion bound, and internal-edge conservation. -/
theorem quadratic_reconstruction_budget (n after : Nat) (stages : List Stage)
    (hstage : ∀ s ∈ stages, StageBound n s)
    (hledger : Ledger 0 after (removedEdges stages))
    (hcount : stages.length ≤ n) : totalCalls stages ≤ 14 * n * n := by
  apply Nat.le_trans (stage_accounting n stages hstage)
  apply quadratic_query_budget n after (removedEdges stages) hledger
  simpa [removedEdges] using hcount

end BlobQueries
