module
public import QuartetApprox.TreeWordClassAt
public import QuartetApprox.TreeWordRouteEmitFrame
public import QuartetApprox.TreeWordBranchRuns
@[expose] public section
namespace QuartetApprox.TreeWordRouteProgram
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def source (i : Fin 3) : Fin 12 := ⟨i.val,by omega⟩
def lookupSlots (i : Fin 3) : Fin 6 → Fin 12 := ![7,source i,8,9,10,11]
def emitSlots : Fin 7 → Fin 12 := fun i => ⟨i.val,by omega⟩
theorem lookupSlots_injective (i : Fin 3) : Function.Injective (lookupSlots i) := by fin_cases i <;> decide
theorem emitSlots_injective : Function.Injective emitSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun q : Fin 12 => q.val) h)

def decoded {Q : Type} : SequenceState Q (TreeWordFiniteDecodeState 2) → Fin 3
  | .second (.done value) => value
  | _ => 2

def keep (a b c : Fin 3) : Fin 3 → Bool := ![decide (a=0),decide (b=0),decide (c=0)]
def classify (i : Fin 3) := TreeWordClassify.program 2 (lookupSlots i)
def emission (a b c : Fin 3) :=
  let P := (TreeWordRouteEmit.program (keep a b c)).mapRegisters emitSlots
  if TreeWordRouteStream.routes a b c then P else { P with code := fun _ => .halt }
def third (a b : Fin 3) := branch (classify 2) (fun q => emission a b (decoded q))
def second (a : Fin 3) := branch (classify 1) (fun q => third a (decoded q))
def program := branch (classify 0) (fun q => second (decoded q))

def emissionRegisters (a b c : Fin 3) (r : RegisterFile 11) :=
  if TreeWordRouteStream.routes a b c then TreeWordRouteEmit.framedResult emitSlots (keep a b c) r else r

theorem emission_runs (a b c : Fin 3) (r : RegisterFile 11) (S : Nat)
    (hsize : ∀ i,(r i).length ≤ S) (h3 : r 3=[]) (h4 : r 4=[]) (h5 : r 5=[]) :
    (emission a b c).Runs (200*(S+1)) r (fun final => final=emissionRegisters a b c r) := by
  by_cases routes : TreeWordRouteStream.routes a b c=true
  · simpa only [emission,emissionRegisters,routes,ite_true] using
      TreeWordRouteEmit.record_runs_saved emitSlots emitSlots_injective (keep a b c) r S
        (hsize 0) (hsize 1) (hsize 2) h3 h4 h5
  · have he : (emission a b c).eval 1 ⟨(emission a b c).start,r⟩=
        some ⟨(emission a b c).start,r⟩ := by simp [emission,routes,eval,step]
    have h : (emission a b c).Runs 1 r (fun final => final=emissionRegisters a b c r) :=
      ⟨⟨(emission a b c).start,r⟩,he,by simp [emissionRegisters,routes]⟩
    exact h.mono (by omega)

noncomputable def lookupRegisters (i : Fin 3) (classes : List (Fin 3)) (x : Nat)
    (hx : x<classes.length) (r : RegisterFile 11) :=
  TreeWordClassAt.registers (lookupSlots i) classes x hx r

theorem lookup_frame (i : Fin 3) (classes : List (Fin 3)) (x : Nat)
    (hx : x<classes.length) (r : RegisterFile 11) (j : Fin 12) (hj : j.val<8) :
    lookupRegisters i classes x hx r j=r j := by
  apply TreeWordClassify.registers_frame (lookupSlots i) (lookupSlots_injective i) _ _ r j
  all_goals
    simp only [lookupSlots,Matrix.cons_val]
    intro he
    have hh := congrArg (fun q : Fin 12 => q.val) he
    norm_num at hh
    omega

noncomputable def registers (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length) (r : RegisterFile 11) :=
  emissionRegisters classes[x] classes[y] classes[z]
    (lookupRegisters 2 classes z hz (lookupRegisters 1 classes y hy (lookupRegisters 0 classes x hx r)))

/-- The complete literal per-request router performs three read-only class
lookups, branches in finite control, emits the agreed nested request word,
and preserves the saved source labels and class array. -/
theorem route_runs (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (S : Nat) (hsize : ∀ i,(r i).length ≤ S)
    (array : r 7=encodeWords (TreeWordClassAt.words classes))
    (h0 : r 0=unary x) (h1 : r 1=unary y) (h2 : r 2=unary z)
    (h3 : r 3=[]) (h4 : r 4=[]) (h5 : r 5=[]) :
    program.Runs (310*(S+1)) r (fun final => final=registers classes x y z hx hy hz r) := by
  let r0 := lookupRegisters 0 classes x hx r
  let r1 := lookupRegisters 1 classes y hy r0
  let r2 := lookupRegisters 2 classes z hz r1
  have frame0 (j : Fin 12) (hj : j.val<8) : r0 j=r j := lookup_frame 0 classes x hx r j hj
  have frame1 (j : Fin 12) (hj : j.val<8) : r1 j=r j :=
    (lookup_frame 1 classes y hy r0 j hj).trans (frame0 j hj)
  have frame2 (j : Fin 12) (hj : j.val<8) : r2 j=r j :=
    (lookup_frame 2 classes z hz r1 j hj).trans (frame1 j hj)
  have size0 : ∀ i,(r0 i).length ≤ S :=
    TreeWordClassAt.registers_bound (lookupSlots 0) (lookupSlots_injective 0) classes x hx r S hsize array
  have array0 : r0 7=encodeWords (TreeWordClassAt.words classes) := (frame0 7 (by decide)).trans array
  have size1 : ∀ i,(r1 i).length ≤ S :=
    TreeWordClassAt.registers_bound (lookupSlots 1) (lookupSlots_injective 1) classes y hy r0 S size0 array0
  have array1 : r1 7=encodeWords (TreeWordClassAt.words classes) := (frame1 7 (by decide)).trans array
  have size2 : ∀ i,(r2 i).length ≤ S :=
    TreeWordClassAt.registers_bound (lookupSlots 2) (lookupSlots_injective 2) classes z hz r1 S size1 array1
  have he0 : (classify 0).eval (35*(S+1)) ⟨(classify 0).start,r⟩=
      some ⟨.second (.done classes[x]),r0⟩ :=
    TreeWordClassAt.eval_at (lookupSlots 0) (lookupSlots_injective 0) classes x hx r S hsize array h0
  have he1 : (classify 1).eval (35*(S+1)) ⟨(classify 1).start,r0⟩=
      some ⟨.second (.done classes[y]),r1⟩ :=
    TreeWordClassAt.eval_at (lookupSlots 1) (lookupSlots_injective 1) classes y hy r0 S size0 array0
      ((frame0 1 (by decide)).trans h1)
  have he2 : (classify 2).eval (35*(S+1)) ⟨(classify 2).start,r1⟩=
      some ⟨.second (.done classes[z]),r2⟩ :=
    TreeWordClassAt.eval_at (lookupSlots 2) (lookupSlots_injective 2) classes z hz r1 S size1 array1
      ((frame1 2 (by decide)).trans h2)
  have hem := emission_runs classes[x] classes[y] classes[z] r2 S size2
    ((frame2 3 (by decide)).trans h3) ((frame2 4 (by decide)).trans h4) ((frame2 5 (by decide)).trans h5)
  have hthird := runs_branch (classify 2) (fun q => emission classes[x] classes[y] (decoded q))
    (35*(S+1)) (200*(S+1)) r1 ⟨.second (.done classes[z]),r2⟩ _ he2 hem
  have hsecond := runs_branch (classify 1) (fun q => third classes[x] (decoded q))
    (35*(S+1)) (35*(S+1)+200*(S+1)+1) r0 ⟨.second (.done classes[y]),r1⟩ _ he1 hthird
  have hwhole := runs_branch (classify 0) (fun q => second (decoded q))
    (35*(S+1)) (35*(S+1)+(35*(S+1)+200*(S+1)+1)+1) r
      ⟨.second (.done classes[x]),r0⟩ _ he0 hsecond
  apply hwhole.mono
  omega

end QuartetApprox.TreeWordRouteProgram
