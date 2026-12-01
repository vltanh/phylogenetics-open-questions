module
public import QuartetApprox.TreeWordRootedSetupProperties
@[expose] public section
namespace QuartetApprox.TreeWordRootedSetup
open WordProgram TreeWordClasses

/-- Literal original input tape setup: save the full profile, parse the
unary n header from a copy, and write only fixed finite-control constants. -/
theorem runs_initial {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop) (zero : l.slot 0=0)
    (Ereg : Fin (K+1)) (safe : ExtraSafe l loop Ereg) (E n S : Nat) (data : Profile)
    (bn : b≤n) (inputSize : (inputCode 3 n data).length≤S) (edgeS : E≤S) (twoS : 2≤S) :
    (program l loop Ereg E).Runs (clock b S) (initialRegisters (inputCode 3 n data))
      (fun final => Ready l loop Ereg E n data final ∧ WordBound S final ∧
        StreamFrame (writes l loop Ereg) final (initialRegisters (inputCode 3 n data))) := by
  have small : WordBound S (initialRegisters (K := K) (inputCode 3 n data)) := by
    intro j
    by_cases same : j=0 <;> simp [initialRegisters,same,inputSize]
  have nS : n≤S := by have hl := inputCode_length_tagStream 3 n data; omega
  have all := runs_file l h loop g Ereg E n S data _ small
    (by simp [initialRegisters,zero]) inputSize (bn.trans nS) edgeS twoS
  exact all.post (fun final hf => by
    rcases hf with ⟨rfl,hsmall⟩
    exact ⟨setup_ready l h loop g zero Ereg safe E n data,hsmall,setup_frame l loop Ereg E n data⟩)

/-- The entire static setup has finite control, for any fixed caller,
anchor count and template edge count. -/
theorem program_finite {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1))
    (Ereg : Fin (K+1)) (E : Nat) : Finite (Control (program l loop Ereg E)) := by
  infer_instance

@[instance_reducible] noncomputable def programFintype {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1))
    (Ereg : Fin (K+1)) (E : Nat) : Fintype (Control (program l loop Ereg E)) :=
  letI : Finite (Control (program l loop Ereg E)) := program_finite l loop Ereg E
  Fintype.ofFinite _

end QuartetApprox.TreeWordRootedSetup
