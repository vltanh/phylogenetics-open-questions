module
public import QuartetApprox.TreeWordEnumerateRuns
public import QuartetApprox.TreeWordEnumerateClock
@[expose] public section
namespace QuartetApprox.TreeWordEnumerate
open WordProgram
variable {K : Nat}

/-- The recursively expanded literal loop controller, with its actual
finite state type. There is no enumeration instruction or tuple oracle. -/
abbrev program {Q : Type} (P : WordProgram K Q) (layers : List (Layer K)) := (nested P layers).2

/-- Polynomial execution and exact outside-first Cartesian semantic fold.
Repeated saved bounds are allowed. The body is an actual fixed program and
must preserve every register outside its explicitly declared writes. -/
theorem runs_polynomial {Q α : Type} (P : WordProgram K Q) (layers : List (Layer K))
    (writes : Finset (Fin (K+1))) (valid : WellFormed layers writes)
    (ns : List Nat) (S C d : Nat) (next : List Nat → α → α) (initial : α)
    (Code : α → RegisterFile K → Prop)
    (stable : ∀ state r i word,i∈workRegisters layers → Code state r → Code state (Function.update r i word))
    (reference : RegisterFile K) (bounds : Bounds layers ns reference) (small : WordBound S reference)
    (code : Code initial reference)
    (body : ∀ tuple,Bounded tuple ns → ∀ state r,Bounds layers ns r → Indices layers tuple r →
      WordBound S r → Code state r →
      P.Runs (C*(S+1)^d) r (fun final => StreamFrame writes final r ∧ WordBound S final ∧ Code (next tuple state) final)) :
    (program P layers).Runs ((C+31*layers.length)*(S+1)^(d+layers.length)) reference (fun final =>
      StreamFrame (mutable layers writes) final reference ∧ WordBound S final ∧ Code (fold next ns initial) final) := by
  exact (nested_runs P layers writes valid ns S (C*(S+1)^d) next initial Code stable reference bounds small code body).mono
    (clock_polynomial layers.length S C d)

theorem program_finite {Q : Type} [Finite Q] (P : WordProgram K Q) (layers : List (Layer K)) :
    Finite (Control (program P layers)) := nested_finite P layers

noncomputable def programFintype {Q : Type} [Finite Q] (P : WordProgram K Q) (layers : List (Layer K)) :
    Fintype (Control (program P layers)) := by
  letI : Finite (Control (program P layers)) := program_finite P layers
  exact Fintype.ofFinite _

end QuartetApprox.TreeWordEnumerate
