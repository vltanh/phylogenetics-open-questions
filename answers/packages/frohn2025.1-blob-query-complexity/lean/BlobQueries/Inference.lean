module

public import BlobQueries.InferenceDefs
public import BlobQueries.Reconstruct
public import BlobQueries.CFDecoder

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}

/-- `lem:pattern` A strict equality pair identifies its exceptional coordinate. -/
theorem pattern (p : ConcordanceFactors) :
    (exactCF p = .first ↔ p 1 = p 2 ∧ p 0 ≠ p 1) ∧
    (exactCF p = .second ↔ p 0 = p 2 ∧ p 0 ≠ p 1) ∧
    (exactCF p = .third ↔ p 0 = p 1 ∧ p 0 ≠ p 2) := by
  by_cases h : p 0 = p 1
  · by_cases h' : p 1 = p 2 <;> simp [exactCF, decodeEqualities, h, h']
  by_cases h' : p 0 = p 2
  · have h12 : p 1 ≠ p 2 := fun e => h (h'.trans e.symm)
    simp [exactCF, decodeEqualities, h', h12, h12.symm]
  by_cases h12 : p 1 = p 2 <;> simp [exactCF, decodeEqualities, h, h', h12]

omit [DecidableEq α] in
theorem Strict.exact {p : QuartetRequest α → ConcordanceFactors} (hp : Strict F p) :
    Exact F (fun q => exactCF (p q)) where
  first h := (pattern _).1.trans (hp.first _ h)
  second h := (pattern _).2.1.trans (hp.second _ h)
  third h := (pattern _).2.2.trans (hp.third _ h)

/-- `lem:cap` Guarded executions issue only valid requests and stay within budget. -/
theorem guard_bounds {β : Type} (O : QuartetRequest α → Answer)
    (k : ℕ) (program : OracleProgram (QuartetRequest α) β) :
    let R := evalOracle O (guarded k program)
    (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ k := by
  induction k generalizing program with
  | zero => cases program <;> simp [guarded, evalOracle]
  | succ k ih =>
    cases program with
    | done => simp [guarded, evalOracle]
    | ask q next =>
      by_cases hv : [q.a, q.b, q.c, q.d].Nodup
      · obtain ⟨hvalid, hq⟩ := ih (next (O q))
        simp only [guarded, hv, ↓reduceIte, evalOracle, List.length_cons]
        exact ⟨fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸
          (show q.Valid from hv)) (hvalid y), Nat.succ_le_succ hq⟩
      · simp [guarded, hv, evalOracle]

/-- `lem:cap` The guard preserves an execution with distinct labels and sufficient budget. -/
theorem guard_exact {β : Type} (O : QuartetRequest α → Answer)
    (k : ℕ) (program : OracleProgram (QuartetRequest α) β)
    (hvalid : ∀ q ∈ (evalOracle O program).queries, q.Valid)
    (hbound : (evalOracle O program).queries.length ≤ k) :
    evalOracle O (guarded k program) =
      ⟨some (evalOracle O program).value, (evalOracle O program).queries⟩ := by
  induction k generalizing program with
  | zero =>
    cases program with
    | done => rfl
    | ask => simp [evalOracle] at hbound
  | succ k ih =>
    cases program with
    | done => rfl
    | ask q next =>
      have hv : [q.a, q.b, q.c, q.d].Nodup := hvalid q (.head _)
      have hi := ih (next (O q)) (fun y hy => hvalid y (.tail _ hy))
        (Nat.le_of_succ_le_succ hbound)
      simp only [guarded, hv, ↓reduceIte, evalOracle, hi]

/-- `lem:cap` The exact strict-cut trace gives a successful guarded result. -/
theorem exactCF_tree [Policy α] [Nonempty H] {p : QuartetRequest α → ConcordanceFactors}
    (hp : Strict F p) (r s : α) (xs : List α) (hnd : (r :: s :: xs).Nodup) :
    evalOracle (fun q => exactCF (p q)) (estimate r s xs) =
      ⟨some (consensus F (r :: s :: xs).toFinset), reference p r s xs⟩ ∧
      (reference p r s xs).length ≤ budget (xs.length + 2) := by
  obtain ⟨hm, hv, hq⟩ := reconstruct_spec hp.exact r s xs hnd
  exact ⟨by rw [estimate, guard_exact _ _ _ hv hq, hm]; rfl, hq⟩

end BlobQueries.Consensus
