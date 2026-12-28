module
public import QuartetApprox.Models
@[expose] public section
namespace QuartetApprox

/-- A finite-control presentation with a named start state. Its alphabet and
moves are exactly those of the original tape machine model. -/
structure FiniteControl (Q : Type) where
  start : Q
  transition : Q → Symbol → Option (Q × Symbol × Bool)

namespace FiniteControl

variable {Q : Type} [Fintype Q]

noncomputable def encode (P : FiniteControl Q) (q : Q) : Fin (Fintype.card Q+1) :=
  by
    classical
    exact if q=P.start then 0 else (Fintype.equivFin Q q).succ

noncomputable def decode (P : FiniteControl Q) (i : Fin (Fintype.card Q+1)) : Q :=
  if h : i.val=0 then P.start else
    (Fintype.equivFin Q).symm ⟨i.val-1, by omega⟩

@[simp] theorem encode_start (P : FiniteControl Q) : P.encode P.start = 0 := by
  simp [encode]

@[simp] theorem decode_encode (P : FiniteControl Q) (q : Q) : P.decode (P.encode q) = q := by
  by_cases hq : q=P.start
  · subst q
    simp [decode, encode]
  · simp [encode, hq, decode, Fin.succ]

/-- Compilation only renames finite states. It preserves the original tape
alphabet, transition action and single-step cost. -/
noncomputable def compile (P : FiniteControl Q) : Machine where
  states := Fintype.card Q
  transition q s := (P.transition (P.decode q) s).map
    (fun (next, written, dir) => (P.encode next, written, dir))

structure Cfg (Q : Type) where
  state : Q
  left : List Symbol
  here : Symbol
  right : List Symbol

def run (P : FiniteControl Q) : Nat → Cfg Q → Option (List Bool)
  | 0, _ => none
  | fuel+1, c =>
    match P.transition c.state c.here with
    | none => some (bits (c.here::c.right))
    | some (next,written,true) =>
      run P fuel ⟨next,written::c.left,c.right.headD .blank,c.right.tail⟩
    | some (next,written,false) =>
      run P fuel ⟨next,c.left.tail,c.left.headD .blank,written::c.right⟩

noncomputable def compileCfg (P : FiniteControl Q) (c : Cfg Q) : Config P.compile :=
  ⟨P.encode c.state, c.left, c.here, c.right⟩

/-- Every finite-control execution is an execution in the original model,
with exactly the same fuel and output. -/
theorem run_compile (P : FiniteControl Q) (fuel : Nat) (c : Cfg Q) :
    QuartetApprox.run P.compile fuel (P.compileCfg c) = P.run fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    simp only [QuartetApprox.run, run, compileCfg, compile, decode_encode]
    cases h : P.transition c.state c.here with
    | none => rfl
    | some step =>
      rcases step with ⟨next, written, dir⟩
      cases dir with
      | false =>
        simpa [compileCfg, compile] using ih
          ⟨next,c.left.tail,c.left.headD .blank,written::c.right⟩
      | true =>
        simpa [compileCfg, compile] using ih
          ⟨next,written::c.left,c.right.headD .blank,c.right.tail⟩

/-- A named-state initial execution gives an original-model execution with
identical input, output and fuel. -/
theorem executes_of_run (P : FiniteControl Q) (input output : List Bool) (fuel : Nat)
    (h : P.run fuel ⟨P.start,[],(input.map Symbol.bit).headD .blank,
      (input.map Symbol.bit).tail⟩=some output) :
    executes P.compile input output fuel := by
  change QuartetApprox.run P.compile fuel _=some output
  convert (P.run_compile fuel _).trans h using 1
  congr 1
  simp only [compileCfg,encode_start]
  rfl

end FiniteControl
end QuartetApprox
