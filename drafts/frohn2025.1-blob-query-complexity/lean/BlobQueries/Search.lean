module

public import BlobQueries.Tournament

@[expose] public section

namespace BlobQueries

/-- No exceptional survivor means no original exceptional branch. -/
theorem none_exceptional {α : Type} (query : α → α → α → Answer)
    (xs : List α) (p : α → Bool)
    (hnd : xs.Nodup)
    (hresponsive : ∀ a ∈ xs, p a = true → Responsive query a)
    (hfind : (reduce query xs.length xs).survivors.find? p = none) :
    ∀ a ∈ xs, p a = false := by
  intro a ha
  cases hp : p a with
  | false => rfl
  | true =>
    have hin := reduce_preserves query a (hresponsive a ha hp) xs.length xs hnd ha
    have hno := List.find?_eq_none.mp hfind a hin
    exact False.elim (hno hp)

/-- Soundness of one centroid round. The pivot contract is the geometric
condition that a connected stem lying beyond no incident edge meets the pivot. -/
theorem localStep_sound {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hresponsive : ∀ s, Valid s → ∀ b ∈ I.branches s,
      exceptional (I.classify s b) = true → Responsive (I.query s) b)
    (haway : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .away →
      Valid (I.child s b) ∧ 2 * size (I.child s b) ≤ size s)
    (hstrong : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .strong →
      Correct (I.strongAnswer s b))
    (hpivot : ∀ s, Valid s →
      (∀ b ∈ I.branches s, exceptional (I.classify s b) = false) →
      Correct (I.pivotAnswer s)) :
    StepSound (localStep I) Valid Correct size := by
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

theorem run_rounds {σ ρ : Type} (step : σ → Step σ ρ) (fuel : Nat) (s : σ) :
    (run step fuel s).rounds ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ fuel ih =>
    cases hstep : step s with
    | done a => simp [run, hstep]
    | more t => have h := ih t; simp only [run, hstep]; omega

/-- Correctness and termination of a search whose positive size halves. -/
theorem run_complete {σ ρ : Type} (step : σ → Step σ ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : StepSound step Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (fuel : Nat) (s : σ) (hs : Valid s) (hsize : size s < 2 ^ fuel) :
    ∃ answer, (run step fuel s).answer = some answer ∧ Correct answer := by
  induction fuel generalizing s with
  | zero => simp only [Nat.pow_zero] at hsize; have hp := hpositive s hs; omega
  | succ fuel ih =>
    have h := hsound s hs
    cases hstep : step s with
    | done answer =>
      exact ⟨answer, by simp [run, hstep], by simpa [hstep] using h⟩
    | more t =>
      have ht : Valid t ∧ 2 * size t ≤ size s := by simpa [hstep] using h
      have hsmall : size t < 2 ^ fuel := by
        rw [Nat.pow_succ] at hsize
        omega
      obtain ⟨answer, hanswer, hcorrect⟩ := ih t ht.1 hsmall
      exact ⟨answer, by simpa [run, hstep] using hanswer, hcorrect⟩

/-- Executable tournament and search, under explicit geometric and oracle
contracts: the answer is correct and no more than `fuel` rounds are used. -/
theorem certified_search {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hresponsive : ∀ s, Valid s → ∀ b ∈ I.branches s,
      exceptional (I.classify s b) = true → Responsive (I.query s) b)
    (haway : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .away →
      Valid (I.child s b) ∧ 2 * size (I.child s b) ≤ size s)
    (hstrong : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .strong →
      Correct (I.strongAnswer s b))
    (hpivot : ∀ s, Valid s →
      (∀ b ∈ I.branches s, exceptional (I.classify s b) = false) →
      Correct (I.pivotAnswer s))
    (hpositive : ∀ s, Valid s → 0 < size s)
    (fuel : Nat) (s : σ) (hs : Valid s) (hsize : size s < 2 ^ fuel) :
    (∃ answer, (run (localStep I) fuel s).answer = some answer ∧ Correct answer) ∧
      (run (localStep I) fuel s).rounds ≤ fuel := by
  exact ⟨run_complete _ _ _ _
    (localStep_sound I Valid Correct size hresponsive haway hstrong hpivot)
    hpositive fuel s hs hsize, run_rounds _ _ _⟩

/-- At most `k` tournament calls and two tests costing at most `k` each. -/
theorem local_query_budget {α : Type} (query : α → α → α → Answer)
    (xs : List α) (k : Nat) (hdegree : xs.length ≤ k) :
    (reduce query xs.length xs).calls +
      (reduce query xs.length xs).survivors.length * k ≤ 3 * k := by
  have hc := reduce_calls query xs.length xs
  have hl := reduce_small query xs.length xs (Nat.le_refl _)
  have hm := Nat.mul_le_mul_right k hl
  omega

theorem runCost_bound {σ ρ : Type} (step : σ → Step σ ρ) (cost : σ → Nat)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : StepSound step Valid Correct size)
    (bound : Nat) (hcost : ∀ s, Valid s → cost s ≤ bound)
    (fuel : Nat) (s : σ) (hs : Valid s) :
    runCost step cost fuel s ≤ bound * fuel := by
  induction fuel generalizing s with
  | zero => simp [runCost]
  | succ fuel ih =>
    have h := hsound s hs
    have hc := hcost s hs
    cases he : step s with
    | done a =>
      simp only [runCost, he, Nat.mul_succ]
      omega
    | more t =>
      have ht : Valid t ∧ 2 * size t ≤ size s := by simpa [he] using h
      have hb := ih t ht.1
      simp only [runCost, he, Nat.mul_succ]
      omega

theorem logarithmic_search {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : StepSound (localStep I) Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (k : Nat) (hdegree : ∀ s, Valid s → (I.branches s).length ≤ k)
    (s : σ) (hs : Valid s) :
    (∃ answer, (run (localStep I) ((size s).log2 + 1) s).answer = some answer ∧
      Correct answer) ∧
    runCost (localStep I)
      (fun t => (reduce (I.query t) (I.branches t).length (I.branches t)).calls +
        (reduce (I.query t) (I.branches t).length (I.branches t)).survivors.length * k)
      ((size s).log2 + 1) s ≤ 3 * k * ((size s).log2 + 1) := by
  constructor
  · exact run_complete _ _ _ _ hsound hpositive _ s hs Nat.lt_log2_self
  · apply runCost_bound _ _ _ _ _ hsound (3 * k)
    · intro t ht
      exact local_query_budget (I.query t) (I.branches t) k (hdegree t ht)
    · exact hs

end BlobQueries
