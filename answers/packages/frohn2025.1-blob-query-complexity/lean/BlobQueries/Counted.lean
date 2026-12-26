module

public import BlobQueries.CountedDefs
public import BlobQueries.Linear

@[expose] public section

namespace BlobQueries

theorem evalOracle_bind {κ α β : Type} (oracle : κ → Answer)
    (p : OracleProgram κ α) (f : α → OracleProgram κ β) :
    evalOracle oracle (p.bind f) =
      let first := evalOracle oracle p
      let second := evalOracle oracle (f first.value)
      ⟨second.value, first.queries ++ second.queries⟩ := by
  induction p with
  | done a => rfl
  | ask q next ih => simp [OracleProgram.bind, evalOracle, ih]

theorem programTest_value {κ : Type} (oracle : κ → Answer) (queries : List κ) :
    (evalOracle oracle (programTest queries)).value = allFirst oracle queries := by
  induction queries with
  | nil => rfl
  | cons q rest ih =>
    cases h : oracle q <;> simp_all [programTest, evalOracle, allFirst]

theorem programTest_queries {κ : Type} (oracle : κ → Answer) (queries : List κ) :
    (evalOracle oracle (programTest queries)).queries.length ≤ queries.length := by
  induction queries with
  | nil => simp [programTest, evalOracle]
  | cons q rest ih =>
    cases h : oracle q <;> simp [programTest, evalOracle, h] <;> omega

theorem programClassify_value {κ : Type} (oracle : κ → Answer) (tests : SideTests κ) :
    (evalOracle oracle (programClassify tests)).value = classifyTests oracle tests := by
  simp [programClassify, evalOracle_bind, evalOracle, programTest_value, classifyTests]

theorem programClassify_queries {κ : Type} (oracle : κ → Answer)
    (tests : SideTests κ) :
    (evalOracle oracle (programClassify tests)).queries.length ≤
      tests.awaySide.length + tests.pivotSide.length := by
  have ha := programTest_queries oracle tests.awaySide
  have hb := programTest_queries oracle tests.pivotSide
  simp only [programClassify, evalOracle_bind, evalOracle, List.append_nil,
    List.length_append]
  omega

theorem programSelect_value {β κ : Type} (oracle : κ → Answer)
    (tests : β → SideTests κ) (xs : List β) :
    (evalOracle oracle (programSelect tests xs)).value =
      (xs.find? (fun b => exceptional (classifyTests oracle (tests b)))).map
        (fun b => (b, classifyTests oracle (tests b))) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    cases h : classifyTests oracle (tests b) <;>
      simp [programSelect, evalOracle_bind, evalOracle, programClassify_value,
        h, exceptional, List.find?, ih]

theorem programSelect_queries {β κ : Type} (oracle : κ → Answer)
    (tests : β → SideTests κ) (xs : List β) (k : Nat)
    (hbudget : ∀ b ∈ xs, (tests b).awaySide.length + (tests b).pivotSide.length ≤ k) :
    (evalOracle oracle (programSelect tests xs)).queries.length ≤ xs.length * k := by
  induction xs with
  | nil => simp [programSelect, evalOracle]
  | cons b rest ih =>
    have hc := Nat.le_trans (programClassify_queries oracle (tests b))
      (hbudget b (by simp))
    have hr := ih (fun c hc => hbudget c (by simp [hc]))
    cases h : classifyTests oracle (tests b) <;>
      simp only [programSelect, evalOracle_bind, programClassify_value, h, exceptional,
        Bool.false_eq_true, ↓reduceIte, evalOracle, List.append_nil, List.length_append,
        List.length_cons, Nat.succ_mul] <;> omega

theorem programTournament_execution {β κ : Type} (oracle : κ → Answer)
    (request : β → β → β → κ) (fuel : Nat) (xs : List β) :
    (evalOracle oracle (programTournament request fuel xs)).value =
        (reduce (fun a b c => oracle (request a b c)) fuel xs).survivors ∧
      (evalOracle oracle (programTournament request fuel xs)).queries.length =
        (reduce (fun a b c => oracle (request a b c)) fuel xs).calls := by
  induction fuel generalizing xs with
  | zero => simp [programTournament, evalOracle, reduce]
  | succ fuel ih =>
    match xs with
    | [] => simp [programTournament, evalOracle, reduce]
    | [a] => simp [programTournament, evalOracle, reduce]
    | [a, b] => simp [programTournament, evalOracle, reduce]
    | a :: b :: c :: rest =>
      have h := ih (picked (oracle (request a b c)) a b c ++ rest)
      simp only [programTournament, evalOracle, reduce, List.length_cons]
      exact ⟨h.1, congrArg (fun n => n + 1) h.2⟩

theorem quartetSideTests_length {τ : Type} (x a b : τ) (as bs : List τ) :
    (quartetSideTests x a b as bs).awaySide.length +
      (quartetSideTests x a b as bs).pivotSide.length + 2 =
      (a :: as).length + (b :: bs).length := by
  simp only [quartetSideTests, List.length_map, List.length_cons]
  omega

/-- The concrete fixed-side plans ask only four-distinct-taxon queries. -/
theorem quartetSideTests_valid {τ : Type} (x a b : τ) (as bs : List τ)
    (hsides : ((a :: as) ++ (b :: bs)).Nodup)
    (hnew : x ∉ (a :: as) ++ (b :: bs)) :
    (∀ q ∈ (quartetSideTests x a b as bs).awaySide, q.Valid) ∧
    (∀ q ∈ (quartetSideTests x a b as bs).pivotSide, q.Valid) := by
  obtain ⟨ha, hb, hcross⟩ := List.nodup_append.mp hsides
  have hab : a ≠ b := hcross a (by simp) b (by simp)
  have hxa : x ≠ a := by intro h; exact hnew (by simp [h])
  have hxb : x ≠ b := by intro h; exact hnew (by simp [h])
  constructor
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
    have haz : a ≠ z := by intro h; subst z; exact (List.nodup_cons.mp ha).1 hz
    have hbz : b ≠ z := (hcross z (by simp [hz]) b (by simp)).symm
    have hxz : x ≠ z := by intro h; exact hnew (by simp [h, hz])
    simp_all [QuartetRequest.Valid, List.nodup_cons, Ne.symm]
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
    have haz : a ≠ z := hcross a (by simp) z (by simp [hz])
    have hbz : b ≠ z := by intro h; subst z; exact (List.nodup_cons.mp hb).1 hz
    have hxz : x ≠ z := by intro h; exact hnew (by simp [h, hz])
    simp_all [QuartetRequest.Valid, List.nodup_cons, Ne.symm]

theorem programLocal_value {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) (s : σ) :
    (evalOracle oracle (programLocal I s)).value = localStep (abstractInterface I oracle) s := by
  have ht := (programTournament_execution oracle (I.request s)
    (I.branches s).length (I.branches s)).1
  simp only [programLocal, evalOracle_bind, evalOracle, programSelect_value, ht,
    localStep, abstractInterface]
  cases h : (reduce (fun a b c => oracle (I.request s a b c))
      (I.branches s).length (I.branches s)).survivors.find?
      (fun b => exceptional (classifyTests oracle (I.tests s b))) with
  | none => rfl
  | some b => cases hc : classifyTests oracle (I.tests s b) <;> simp [hc]

theorem programLocal_queries {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) (s : σ) (k : Nat)
    (htests : ∀ b ∈ I.branches s,
      (I.tests s b).awaySide.length + (I.tests s b).pivotSide.length ≤ k) :
    (evalOracle oracle (programLocal I s)).queries.length ≤
      (reduce (fun a b c => oracle (I.request s a b c))
        (I.branches s).length (I.branches s)).calls +
      (reduce (fun a b c => oracle (I.request s a b c))
        (I.branches s).length (I.branches s)).survivors.length * k := by
  have ht := programTournament_execution oracle (I.request s)
    (I.branches s).length (I.branches s)
  have hs := programSelect_queries oracle (I.tests s)
    (reduce (fun a b c => oracle (I.request s a b c))
      (I.branches s).length (I.branches s)).survivors k
    (fun b hb => htests b (reduce_subset _ _ _ b hb))
  simp only [programLocal, evalOracle_bind, evalOracle, List.append_nil,
    List.length_append, ht.1, ht.2]
  omega

/-- A bound on actual requests, derived from the explicit side-test lists. -/
theorem programLocal_budget {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) (s : σ) (k : Nat)
    (hdegree : (I.branches s).length ≤ k)
    (htests : ∀ b ∈ I.branches s,
      (I.tests s b).awaySide.length + (I.tests s b).pivotSide.length ≤ k) :
    (evalOracle oracle (programLocal I s)).queries.length ≤ 3 * k := by
  exact Nat.le_trans (programLocal_queries I oracle s k htests)
    (local_query_budget _ _ k hdegree)

theorem programRun_value {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) (fuel : Nat) (s : σ) :
    (evalOracle oracle (programRun I fuel s)).value =
      run (localStep (abstractInterface I oracle)) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [programRun] at ih
    simp only [programRun, evalOracle_bind, programLocal_value]
    cases h : localStep (abstractInterface I oracle) s with
    | done a => simp [evalOracle, run, h]
    | more t => simp [evalOracle_bind, evalOracle, run, h, ih]

/-- The trace counts the actual primitive requests, accumulated along the
executed path rather than assigned afterward to abstract stages. -/
theorem programRun_queries {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) (fuel : Nat) (s : σ) :
    (evalOracle oracle (programRun I fuel s)).queries.length =
      runCost (localStep (abstractInterface I oracle))
        (fun t => (evalOracle oracle (programLocal I t)).queries.length) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [programRun] at ih
    simp only [programRun, evalOracle_bind, programLocal_value]
    cases h : localStep (abstractInterface I oracle) s with
    | done a => simp [evalOracle, runCost, h]
    | more t =>
      simp [evalOracle_bind, evalOracle, List.length_append, runCost, h, ih]

/-- The executable adaptive protocol returns the certified answer and makes
at most `12 * size s` primitive oracle requests. Classification costs follow
from the provided lists of fixed-side requests; they are not opaque charges. -/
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
  constructor
  · rw [programRun_value]
    exact compressed_run_complete _ _ _ _ hsound hpositive _ s hs (by omega)
  · rw [programRun_queries]
    apply compressed_runCost _ _ _ _ _ hsound
    · intro t ht
      exact programLocal_budget I oracle t (size t) (hdegree t ht) (htests t ht)
    · exact hs

end BlobQueries
