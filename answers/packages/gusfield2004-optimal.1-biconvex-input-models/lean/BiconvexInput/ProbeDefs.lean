module

public import BiconvexInput.SwitchDefs

@[expose] public section
namespace BiconvexInput

inductive Probe (p q : ℕ)
  | row (x : Twin p) (j : Fin q)
  | col (y : Twin q) (i : Fin p)
  | edge (x : Twin p) (y : Twin q)

def address {p q : ℕ} : Probe p q → Fin p × Fin q
  | .row x j => (x.1,j)
  | .col y i => (i,y.1)
  | .edge x y => (x.1,y.1)

def readProbe {p q : ℕ} (F : Fin p × Fin q → Bool) : Probe p q → ℕ
  | .row x j => twinLabel (switchRow F x j)
  | .col y i => rowLabel (switchCol F y (some i))
  | .edge x y => if y.2 = turn x.2 (F (x.1,y.1)) then 1 else 0

inductive ListTree (p q : ℕ) (Out : Type*)
  | done (answer : Out)
  | ask (probe : Probe p q) (next : ℕ → ListTree p q Out)

def listEval {p q : ℕ} {Out : Type*} (F : Fin p × Fin q → Bool) :
    ListTree p q Out → Out
  | .done x => x
  | .ask c next => listEval F (next (readProbe F c))

def probes {p q : ℕ} {Out : Type*} (F : Fin p × Fin q → Bool) :
    ListTree p q Out → ℕ
  | .done _ => 0
  | .ask c next => 1 + probes F (next (readProbe F c))

def compileList {p q : ℕ} {Out : Type*} :
    ListTree p q Out → QueryTree (Fin p × Fin q) Out
  | .done x => .done x
  | .ask c next => .ask (address c)
      (compileList (next (readProbe (fun _ => false) c)))
      (compileList (next (readProbe (fun _ => true) c)))

noncomputable def recognized {p q : ℕ} (F : Fin p × Fin q → Bool) : Bool := by
  classical
  exact decide (Biconvex (twinGraph F))

noncomputable def listError {p q : ℕ} {S : Type*} [Fintype S]
    (weight : S → ℝ) (D : S → ListTree p q Bool) (F : Fin p × Fin q → Bool) : ℝ :=
  expectation weight (fun s => bit (listEval F (D s) ≠ recognized F))

end BiconvexInput
