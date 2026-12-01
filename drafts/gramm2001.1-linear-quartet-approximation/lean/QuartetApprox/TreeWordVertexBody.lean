module
public import QuartetApprox.TreeWordVertexEmit
public import QuartetApprox.TreeWordRouteRequests
@[expose] public section
namespace QuartetApprox.TreeWordVertexBody
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def lookupSlots : Fin 6 → Fin 9 := ![1,0,4,5,6,7]
def emitSlots : Fin 4 → Fin 9 := ![0,2,3,8]
def classify := TreeWordClassify.program 2 lookupSlots
def emission (value : Fin 3) :=
  let P := TreeWordVertexEmit.program.mapRegisters emitSlots
  if value=0 then P else { P with code := fun _ => .halt }
def program := branch classify (fun q => emission (TreeWordRouteProgram.decoded q))

def emissionRegisters (value : Fin 3) (x : Nat) (r : RegisterFile 8) :=
  if value=0 then TreeWordVertexEmit.framedResult emitSlots x r else r

theorem emission_runs (value : Fin 3) (x S : Nat) (r : RegisterFile 8)
    (h0 : r 0=unary x) (hx : x ≤ S) (h2 : (r 2).length ≤ S) (h3 : (r 3).length ≤ S) :
    (emission value).Runs (30*(S+1)) r (fun final => final=emissionRegisters value x r) := by
  by_cases hv : value=0
  · have he := TreeWordVertexEmit.eval_emit_saved emitSlots (by decide) x r h0
    have hrun : (emission value).Runs ((r 2).length+(r 3).length+14*x+29) r
        (fun final => final=emissionRegisters value x r) := by
      refine ⟨⟨.second (.second (.second .halt)),TreeWordVertexEmit.framedResult emitSlots x r⟩,?_,?_⟩
      · rw [show (emission value).start=TreeWordVertexEmit.program.start by simp only [emission,hv,ite_true]; rfl]
        simpa only [emission,hv,ite_true,emitSlots,Matrix.cons_val] using he
      · simp only [emissionRegisters,hv,ite_true]
    exact hrun.mono (by omega)
  · have he : (emission value).eval 1 ⟨(emission value).start,r⟩=some ⟨(emission value).start,r⟩ := by
      simp [emission,hv,eval,step]
    have hrun : (emission value).Runs 1 r (fun final => final=emissionRegisters value x r) :=
      ⟨⟨(emission value).start,r⟩,he,by simp [emissionRegisters,hv]⟩
    exact hrun.mono (by omega)

theorem emission_bound (value : Fin 3) (x S : Nat) (r : RegisterFile 8)
    (small : ∀ i,i≠8 → (r i).length ≤ S) :
    ∀ i,i≠8 → (emissionRegisters value x r i).length ≤ S := by
  intro i hi8
  by_cases hv : value=0
  · rw [emissionRegisters,ite_eq_left hv]
    by_cases hi2 : i=2
    · subst i; simp [TreeWordVertexEmit.framedResult,emitSlots,Function.update]
    by_cases hi3 : i=3
    · subst i; simp [TreeWordVertexEmit.framedResult,emitSlots,Function.update]
    simpa [TreeWordVertexEmit.framedResult,emitSlots,Function.update,hi2,hi3,hi8] using small i hi8
  · simpa only [emissionRegisters,hv,ite_false] using small i hi8

noncomputable def registers (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length) (r : RegisterFile 8) :=
  emissionRegisters classes[x] x (TreeWordClassAt.registers lookupSlots classes x hx r)

def emits (value : Fin 3) (x : Nat) := if value=0 then encodeWord (unary (x+1)) else []

theorem lookup_frame (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length)
    (r : RegisterFile 8) (j : Fin 9) (outside : j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7) :
    TreeWordClassAt.registers lookupSlots classes x hx r j=r j :=
  TreeWordClassify.registers_frame lookupSlots (by decide) _ _ r j outside.1 outside.2.1 outside.2.2.1 outside.2.2.2

theorem runs (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length) (S : Nat) (r : RegisterFile 8)
    (small : ∀ i,i≠8 → (r i).length ≤ S)
    (array : r 1=encodeWords (TreeWordClassAt.words classes)) (source : r 0=unary x) :
    program.Runs (70*(S+1)) r (fun final =>
      final=registers classes x hx r ∧ (∀ i,i≠8 → (final i).length ≤ S) ∧
      final 0=r 0 ∧ final 1=r 1 ∧ final 8=(emits classes[x] x).reverse++r 8) := by
  let r0 := TreeWordClassAt.registers lookupSlots classes x hx r
  have saved (j : Fin 9) (hj : j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7) : r0 j=r j := lookup_frame classes x hx r j hj
  have small0 : ∀ i,i≠8 → (r0 i).length ≤ S :=
    TreeWordClassAt.registers_bound_except lookupSlots (by decide) classes x hx r S 8 (by decide) small array
  have he : classify.eval (35*(S+1)) ⟨classify.start,r⟩=some ⟨.second (.done classes[x]),r0⟩ :=
    TreeWordClassAt.eval_at_local lookupSlots (by decide) classes x hx r S (by
      intro i
      exact small _ (by fin_cases i <;> decide)) array source
  have hsource : r0 0=unary x := (saved 0 (by decide)).trans source
  have xS : x ≤ S := by have hs := small 0 (by decide); rw [source,TreeWordRelabel.unary_length] at hs; exact hs
  have hem := emission_runs classes[x] x S r0 hsource xS (small0 2 (by decide)) (small0 3 (by decide))
  have h := runs_branch classify (fun q => emission (TreeWordRouteProgram.decoded q))
    (35*(S+1)) (30*(S+1)) r ⟨.second (.done classes[x]),r0⟩ _ he hem
  exact (h.mono (by omega)).post (by
    intro final hf
    subst final
    refine ⟨rfl,emission_bound classes[x] x S r0 small0,?_,?_,?_⟩
    · by_cases hv : classes[x]=0 <;>
        simpa [emissionRegisters,hv,TreeWordVertexEmit.framedResult,emitSlots,Function.update]
          using saved 0 (by decide)
    · by_cases hv : classes[x]=0 <;>
        simpa [emissionRegisters,hv,TreeWordVertexEmit.framedResult,emitSlots,Function.update]
          using saved 1 (by decide)
    · by_cases hv : classes[x]=0 <;>
        simp [emissionRegisters,emits,hv,TreeWordVertexEmit.framedResult,emitSlots,Function.update,saved 8 (by decide)])

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordVertexBody
