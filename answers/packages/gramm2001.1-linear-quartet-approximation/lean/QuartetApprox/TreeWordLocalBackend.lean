module
public import QuartetApprox.TreeWordLocalBackendSource
public import QuartetApprox.TreeWordAnchorLayout
@[expose] public section
namespace QuartetApprox.TreeWordLocalBackend
open WordProgram
set_option maxRecDepth 8000
set_option synthInstance.maxSize 30000

def copySlots {K : Nat} (slot : Fin 32 → Fin (K+1)) (profile : Fin (K+1)) : Fin 3 → Fin (K+1) :=
  ![profile,slot 18,slot 0]
def callSlots {K : Nat} (slot : Fin 32 → Fin (K+1)) : Fin 4 → Fin (K+1) :=
  fun i => slot (![0,12,13,14] i)
def program {K : Nat} (M : Machine) (slot : Fin 32 → Fin (K+1)) (profile : Fin (K+1)) :=
  sequence (copyProgram (copySlots slot profile))
    (sequence (TreeWordLocalWire.program.mapRegisters slot) (TreeWordOriginalCall.program M (callSlots slot)))
def clock (C d S : Nat) :=
  10*(S+1)+(TreeWordLocalWire.clock S+TreeWordOriginalCall.clock C d S+1)+1

theorem copySlots_injective {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile : Fin (K+1)) (outside : ∀ i,profile≠slot i) : Function.Injective (copySlots slot profile) := by
  have h0 := outside 18
  have h1 := outside 0
  have h0' := Ne.symm h0
  have h1' := Ne.symm h1
  have h2 := hi.ne (show (18 : Fin 32)≠0 by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [copySlots]
theorem callSlots_injective {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (callSlots slot) :=
  hi.comp (by decide : Function.Injective (fun i : Fin 4 => (![0,12,13,14] i : Fin 32)))

/-- A computed original-profile class array is converted to literal local
requests and run through the fully implemented original tape min-cut machine. -/
theorem runs_local {K : Nat} (M : Machine) (C d : Nat) (backend : Spec M C d)
    (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile : Fin (K+1)) (outside : ∀ i,profile≠slot i)
    (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) (he : e∈edgeNames B)
    (n S : Nat) (sub : extra⊆Finset.range n) (nS : n ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r profile=inputCode 3 n data)
    (array : r (slot 15)=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)))
    (small : WordBound S r)
    (wireSize : (TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e).length ≤ S)
    (treeSize : 3*(n+2)^2 ≤ S) :
    (program M slot profile).Runs (clock C d S) r (fun final => ∃ N : Tree Nat,
      (labels N).Perm (TreeWordLocalInput.vertices extra loc e) ∧
      MinCut.RecursiveMinCut (TreeWordLocalInput.requests B extra loc (completeRequests n data) e) N ∧
      final (slot 0)=outputCode N ∧ WordBound S final ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  obtain ⟨N,hlabels,hrecursive,hexec⟩ := source_output M C d backend B extra loc (completeRequests n data) e
  have hsize : (outputCode N).length ≤ S := (output_size n extra sub loc e N hlabels).trans treeSize
  obtain ⟨copied,hcopy,hcopied,hcopySmall⟩ := TreeWordAnchor.copy_runs (copySlots slot profile)
    (copySlots_injective slot hi profile outside) S r small
  have hinput : copied.registers (slot 18)=inputCode 3 n data := by
    rw [hcopied]
    exact (copyRegisters_target (copySlots slot profile) r).trans input
  have harray : copied.registers (slot 15)=encodeWords
      (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)) := by
    rw [hcopied,copyRegisters_frame (copySlots slot profile) r (slot 15)
      (hi.ne (show (15 : Fin 32)≠18 by decide)) (hi.ne (show (15 : Fin 32)≠0 by decide))]
    exact array
  obtain ⟨wired,hwire,hwireInput,hwireSmall,hwireArray,hwireFrame⟩ :=
    TreeWordLocalWire.wire_runs_saved slot hi B extra loc e he n S sub nS data copied.registers hinput harray
      (fun i _ _ => hcopySmall (slot i)) (hcopySmall (slot 20)) wireSize
  have hwsmall : WordBound S wired.registers := by
    intro j
    by_cases hj : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := hj
      exact hwireSmall i
    · rw [hwireFrame j hj]
      exact hcopySmall j
  obtain ⟨called,hcall,houtput,hempty,hcalledSmall,hcalledFrame⟩ := TreeWordOriginalCall.runs_call M
    (callSlots slot) (callSlots_injective slot hi) (TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e)
    (outputCode N) C d S wired.registers hexec hwireInput wireSize hsize hwsmall
  have htail := sequence_eval (TreeWordLocalWire.program.mapRegisters slot)
    (TreeWordOriginalCall.program M (callSlots slot)) _ _ _ _ _ hwire hcall
  have hall := sequence_eval (copyProgram (copySlots slot profile))
    (sequence (TreeWordLocalWire.program.mapRegisters slot) (TreeWordOriginalCall.program M (callSlots slot)))
    _ _ _ _ _ hcopy htail
  refine ⟨_,hall,N,hlabels,hrecursive,houtput,hcalledSmall,?_⟩
  intro j hj
  have hout : ¬∃ i,callSlots slot i=j := by
    rintro ⟨i,hi⟩
    exact hj ⟨![0,12,13,14] i,hi⟩
  change called.registers j=r j
  rw [hcalledFrame j hout,hwireFrame j hj,hcopied]
  exact copyRegisters_frame (copySlots slot profile) r j
    (by intro he; exact hj ⟨18,he.symm⟩) (by intro he; exact hj ⟨0,he.symm⟩)

theorem program_finite {K : Nat} (M : Machine) (slot : Fin 32 → Fin (K+1)) (profile : Fin (K+1)) :
    Finite (Control (program M slot profile)) := by infer_instance

end QuartetApprox.TreeWordLocalBackend
