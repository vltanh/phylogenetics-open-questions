module

public import BiconvexInput.ProbeDefs
public import BiconvexInput.Recognition

@[expose] public section
namespace BiconvexInput

theorem read_entry {p q : ℕ} (F : Fin p × Fin q → Bool) (x : Twin p) (y : Twin q) :
    readProbe F (.edge x y) = 1 ↔ twinGraph F (some x) y := by
  simp [readProbe,twinGraph]

theorem probe_cell {p q : ℕ} (F : Fin p × Fin q → Bool) (c : Probe p q) :
    readProbe F c = readProbe (fun _ => F (address c)) c := by
  cases c <;> rfl

theorem probe_simulation {p q : ℕ} {Out : Type*} (F : Fin p × Fin q → Bool)
    (D : ListTree p q Out) :
    (compileList D).eval F = listEval F D ∧
      ((compileList D).transcript F).length = probes F D := by
  induction D with
  | done x => simp [compileList,QueryTree.eval,QueryTree.transcript,listEval,probes]
  | ask c next ih =>
    have val := probe_cell F c
    cases e : F (address c) <;> rw [e] at val <;>
      simp [compileList,QueryTree.eval,QueryTree.transcript,listEval,probes,e,val,ih,Nat.add_comm]

theorem switched_answers {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    recognized (blank p q) = true ∧
    ∀ i : Fin p × Fin q, recognized (toggle i) = false := by
  classical
  simp [recognized,blank_biconvex,toggle_not_biconvex hp hq]

theorem sorted_list_bound {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (D : ListTree p q Bool)
    (yes : listEval (blank p q) D = recognized (blank p q))
    (no : ∀ i, listEval (toggle i) D = recognized (toggle i)) :
    p*q ≤ probes (blank p q) D := by
  obtain ⟨a,b⟩ := switched_answers hp hq
  rw [← (probe_simulation _ D).2]
  apply list_deterministic
  · rw [(probe_simulation _ D).1,yes,a]
  · intro i
    rw [(probe_simulation _ D).1,no,b]

theorem sorted_list_randomized {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {S : Type*} [Fintype S] (weight : S → ℝ) (hw : ∀ s, 0 ≤ weight s)
    (hsum : ∑ s, weight s = 1) (D : S → ListTree p q Bool) (ε : ℝ)
    (yes : listError weight D (blank p q) ≤ ε)
    (no : ∀ i, listError weight D (toggle i) ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectation weight (fun s => (probes (blank p q) (D s) : ℝ)) := by
  obtain ⟨a,b⟩ := switched_answers hp hq
  have eq (F : Fin p × Fin q → Bool) :
      error weight (fun s => compileList (D s)) F (recognized F) = listError weight D F := by
    simp only [error,listError,(probe_simulation _ _).1]
  have goal := list_randomized weight hw hsum (fun s => compileList (D s)) ε
    (by rw [← a,eq]; exact yes)
    (fun i => by rw [← b i,eq]; exact no i)
  simpa only [expectedQueries,(probe_simulation _ _).2] using goal

end BiconvexInput
