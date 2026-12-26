module
public import QuartetApprox.TreeWordVertexInput
public import QuartetApprox.TreeWordLocalPack
@[expose] public section
namespace QuartetApprox.TreeWordLocalWire
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def saveSlots : Fin 2 → Fin 32 := ![20,16]
def saveMove := WordMove.program.mapRegisters saveSlots
def saveVertices := sequence (clearProgram (16 : Fin 32)) saveMove
def restoreSlots : Fin 2 → Fin 32 := ![20,18]
def restoreRequests := WordMove.program.mapRegisters restoreSlots
def packSlots : Fin 5 → Fin 32 := ![16,18,0,12,13]
def pack := TreeWordLocalPack.program.mapRegisters packSlots

def savedRegisters (bytes : List Bool) (r : RegisterFile 31) :=
  Function.update (Function.update r 20 []) 16 bytes
def restoredRegisters (bytes : List Bool) (r : RegisterFile 31) :=
  Function.update (Function.update r 20 []) 18 bytes
def packedRegisters (r : RegisterFile 31) :=
  Function.update (Function.update (Function.update r 12 []) 13 []) 0 (encodeWords [r 16,r 18])

theorem eval_save (bytes : List Bool) (r : RegisterFile 31) (source : r 20=bytes.reverse) :
    saveVertices.eval ((r 16).length+2*bytes.length+5) ⟨saveVertices.start,r⟩=
      some ⟨.second .halt,savedRegisters bytes r⟩ := by
  let r0 := Function.update r (16 : Fin 32) []
  have hc := eval_clearProgram (16 : Fin 32) r
  have hm := TreeWordEncodeSaved.move_saved saveSlots (by decide) bytes.reverse [] r0
    (by simpa [r0,saveSlots,Function.update] using source) (by simp [r0,saveSlots])
  have hreg : Function.update (Function.update r0 (saveSlots 0) []) (saveSlots 1)
      (bytes.reverse.reverse++[])=savedRegisters bytes r := by
    funext j
    by_cases h16 : j=16
    · subst j; simp [savedRegisters,saveSlots,Function.update]
    by_cases h20 : j=20
    · subst j; simp [savedRegisters,r0,saveSlots,Function.update]
    simp [savedRegisters,r0,saveSlots,Function.update,h16,h20]
  rw [hreg,List.length_reverse] at hm
  have h := sequence_eval (clearProgram (16 : Fin 32)) saveMove _ _ _ _ _ hc hm
  have hclock : (r 16).length+2+(2*bytes.length+2)+1=(r 16).length+2*bytes.length+5 := by omega
  rw [hclock] at h
  rw [show saveVertices.start=.first false from rfl]
  simpa only [saveVertices,WordConfig.mapState] using h

theorem saved_small (bytes : List Bool) (r : RegisterFile 31) (S : Nat)
    (small : StreamSmall S (18 : Fin 32) 20 r) (size : bytes.length ≤ S) :
    StreamSmall S (18 : Fin 32) 20 (savedRegisters bytes r) := by
  intro j h18 h20
  by_cases h16 : j=16
  · subst j; simpa only [savedRegisters,Function.update_self] using size
  · simpa only [savedRegisters,Function.update_of_ne h16,Function.update_of_ne h20] using small j h18 h20

theorem eval_restore (bytes : List Bool) (r : RegisterFile 31)
    (source : r 20=bytes.reverse) (empty : r 18=[]) :
    restoreRequests.eval (2*bytes.length+2) ⟨restoreRequests.start,r⟩=
      some ⟨.halt,restoredRegisters bytes r⟩ := by
  rw [show restoreRequests.start=.read from rfl]
  simpa only [restoreRequests,restoreSlots,Matrix.cons_val_zero,Matrix.cons_val_one,List.length_reverse,
    List.reverse_reverse,List.append_nil,restoredRegisters] using
    TreeWordEncodeSaved.move_saved restoreSlots (by decide) bytes.reverse [] r source empty

theorem restored_small (bytes : List Bool) (r : RegisterFile 31) (S : Nat)
    (small : StreamSmall S (18 : Fin 32) 20 r) :
    StreamSmall S (18 : Fin 32) 20 (restoredRegisters bytes r) := by
  intro j h18 h20
  simpa only [restoredRegisters,Function.update_of_ne h18,Function.update_of_ne h20] using small j h18 h20

def packClock (r : RegisterFile 31) :=
  (r 0).length+(r 12).length+(r 13).length+12*((r 16).length+(r 18).length)+38

theorem eval_pack (r : RegisterFile 31) :
    pack.eval (packClock r) ⟨pack.start,r⟩=
      some ⟨.second (.second (.second (.second .halt))),packedRegisters r⟩ := by
  rw [show pack.start=TreeWordLocalPack.program.start from rfl]
  simpa only [pack,packSlots,packClock,TreeWordLocalPack.framedResult,Matrix.cons_val,packedRegisters] using
    TreeWordLocalPack.eval_pack_saved packSlots (by decide) r

theorem packClock_bound (r : RegisterFile 31) (S : Nat) (small : ∀ i,(r i).length ≤ S) :
    packClock r ≤ 40*(S+1) := by
  have h0 := small 0
  have h12 := small 12
  have h13 := small 13
  have h16 := small 16
  have h18 := small 18
  dsimp only [packClock]
  omega

theorem packed_bound (r : RegisterFile 31) (S : Nat) (small : ∀ i,(r i).length ≤ S)
    (size : (encodeWords [r 16,r 18]).length ≤ S) :
    ∀ i,(packedRegisters r i).length ≤ S := by
  intro i
  by_cases h0 : i=0
  · subst i; simpa only [packedRegisters,Function.update_self] using size
  by_cases h12 : i=12
  · subst i; simp [packedRegisters,Function.update]
  by_cases h13 : i=13
  · subst i; simp [packedRegisters,Function.update]
  simpa only [packedRegisters,Function.update_of_ne h0,Function.update_of_ne h12,Function.update_of_ne h13]
    using small i

end QuartetApprox.TreeWordLocalWire
