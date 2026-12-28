module

public import BiconvexInput.PortDefs

@[expose] public section
namespace BiconvexInput

abbrev Token (k : ℕ) := Option (Fin k)
abbrev Layout (k : ℕ) := Fin k → Equiv.Perm (Token k)

def exchange {k : ℕ} (i : Fin k) (u : Token k) (σ : Layout k) : Layout k :=
  fun a => if a = i then (σ a).trans (Equiv.swap none u) else σ a

inductive Scan (k : ℕ)
  | answer (size : ℕ)
  | ask (i : Fin k) (s : Bool) (h : Fin 4) (j : Token k) (next : ℕ → Scan k)

def readSlot {k : ℕ} (σ : Layout k) (tag : Option (Fin k))
    (i : Fin k) (s : Bool) (h : Fin 4) (j : Token k) : ℕ :=
  front i s h (decide (tag = some i)) (σ i j)

def scanValue {k : ℕ} (σ : Layout k) (tag : Option (Fin k)) : Scan k → ℕ
  | .answer a => a
  | .ask i s h j next => scanValue σ tag (next (readSlot σ tag i s h j))

def trail {k : ℕ} (σ : Layout k) : Scan k → List (Fin k × Token k)
  | .answer _ => []
  | .ask i s h j next => (i,σ i j) :: trail σ (next (readSlot σ none i s h j))

noncomputable def scanError {k : ℕ} {S : Type*} [Fintype S]
    (weight : S → ℝ) (D : S → Scan k) (σ : Layout k) (tag : Option (Fin k)) (goal : ℕ) :=
  expectation weight (fun s => bit (scanValue σ tag (D s) ≠ goal))

noncomputable def scanCost {k : ℕ} {S : Type*} [Fintype S]
    (weight : S → ℝ) (D : S → Scan k) (σ : Layout k) :=
  expectation weight (fun s => ((trail σ (D s)).length : ℝ))

noncomputable def seen {k : ℕ} (D : Scan k) (σ : Layout k) (i : Fin k) (u : Token k) : ℝ :=
  bit ((i,u) ∈ trail σ D)

end BiconvexInput
