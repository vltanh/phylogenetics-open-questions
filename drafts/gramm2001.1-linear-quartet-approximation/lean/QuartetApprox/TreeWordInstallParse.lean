module
public import QuartetApprox.TreeWordInstallLists
public import QuartetApprox.MinCutWordLocalParseFields
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Parse
open WordProgram MinCut.Word

def slots (i : Fin 8) : Fin 16 := ⟨i.val,by omega⟩
theorem slots_injective : Function.Injective slots := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 16 => x.val) h

def program := LocalParse.fields.mapRegisters slots

theorem runs_program (a b : List Bool) (file : RegisterFile 15) (S : Nat) (size : WordBound S file)
    (input : file 0=encodeWords [a,b]) :
    program.Runs (40*(S+1)) file (fun out => out 0=file 0 ∧ out 1=a ∧ out 2=b ∧ WordBound S out ∧ out 14=file 14) := by
  let localFile : RegisterFile 7 := fun i => file (slots i)
  obtain ⟨last,he,h0,h1,h2,h3,h4,h5,h6,h7,bound⟩ := LocalParse.fields_runs a b S localFile (fun i => size _) input
  have hm := eval_mapRegisters LocalParse.fields slots slots_injective file (40*(S+1)) ⟨LocalParse.fields.start,localFile⟩
  rw [he,Option.map_some] at hm
  have embedded : Function.extend slots localFile file=file := extend_registerFile_self slots slots_injective file
  refine ⟨last.mapRegisters slots file,?_,?_,?_,?_,?_,?_⟩
  · simpa only [program,WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hm
  · simpa only [WordConfig.mapRegisters,← show slots 0=0 from rfl,slots_injective.extend_apply,localFile] using h0
  · simpa only [WordConfig.mapRegisters,← show slots 1=1 from rfl,slots_injective.extend_apply] using h1
  · simpa only [WordConfig.mapRegisters,← show slots 2=2 from rfl,slots_injective.extend_apply] using h2
  · intro j
    by_cases h : ∃ i,slots i=j
    · obtain ⟨i,rfl⟩ := h
      simpa only [WordConfig.mapRegisters,slots_injective.extend_apply] using bound i
    · simpa only [WordConfig.mapRegisters,Function.extend_apply' _ _ _ h] using size j
  · exact Function.extend_apply' _ _ _ (by decide)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordInstall.Parse
