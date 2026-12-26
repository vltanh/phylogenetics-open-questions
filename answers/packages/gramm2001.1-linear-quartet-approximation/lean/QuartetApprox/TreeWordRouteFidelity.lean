module
public import QuartetApprox.TreeWordRouteProgram
@[expose] public section
namespace QuartetApprox.TreeWordRouteProgram
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

noncomputable def lookupAll (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length) (r : RegisterFile 11) :=
  lookupRegisters 2 classes z hz (lookupRegisters 1 classes y hy (lookupRegisters 0 classes x hx r))

theorem lookupAll_frame (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (j : Fin 12) (hj : j.val<8) :
    lookupAll classes x y z hx hy hz r j=r j := by
  unfold lookupAll
  rw [lookup_frame 2 classes z hz _ j hj,lookup_frame 1 classes y hy _ j hj,
    lookup_frame 0 classes x hx r j hj]

def requestBits (request : Option (Request Nat)) : List Bool :=
  request.toList.flatMap (fun q => encodeWord (TreeWordLocalInput.requestWord q))

/-- Exact emitted bytes of the finite routing table, including the empty
emission for a fixed request. All labels are the original optionCode labels. -/
theorem accumulator (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (h0 : r 0=unary x) (h1 : r 1=unary y) (h2 : r 2=unary z) :
    registers classes x y z hx hy hz r 6=
      (requestBits (TreeWordRouteStream.finiteRoute classes[x] classes[y] classes[z] ⟨x,y,z,1⟩)).reverse++r 6 := by
  let a := classes[x]
  let b := classes[y]
  let c := classes[z]
  let r2 := lookupAll classes x y z hx hy hz r
  have hf (j : Fin 12) (hj : j.val<8) : r2 j=r j := lookupAll_frame classes x y z hx hy hz r j hj
  have hrecord := TreeWordRouteEmit.record_request (keep a b c) x y z (fun i => r2 (emitSlots i))
    ((hf 0 (by decide)).trans h0) ((hf 1 (by decide)).trans h1) ((hf 2 (by decide)).trans h2)
  have hrec : TreeWordRouteEmit.framedRecord emitSlots (keep a b c) r2=
      TreeWordLocalInput.requestWord ⟨if a=0 then x+1 else 0,
        if b=0 then y+1 else 0,if c=0 then z+1 else 0,1⟩ := by
    simpa [TreeWordRouteEmit.framedRecord,keep] using hrecord
  change emissionRegisters a b c r2 6=
    (requestBits (TreeWordRouteStream.finiteRoute a b c ⟨x,y,z,1⟩)).reverse++r 6
  by_cases routes : TreeWordRouteStream.routes a b c=true
  · simp only [emissionRegisters,routes,ite_true,TreeWordRouteEmit.framedResult,
      show emitSlots 6=(6 : Fin 12) from rfl,Function.update_self,hrec,hf 6 (by decide)]
    simp only [requestBits,TreeWordRouteStream.finiteRoute,routes,ite_true,Option.toList_some,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
  · rw [emissionRegisters,if_neg routes,hf 6 (by decide)]
    simp [requestBits,TreeWordRouteStream.finiteRoute,routes,a,b,c]

/-- Saved source coordinates and the literal class array survive a route. -/
theorem saved_frame (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (j : Fin 12) (saved : j=0 ∨ j=1 ∨ j=2 ∨ j=7) :
    registers classes x y z hx hy hz r j=r j := by
  let r2 := lookupAll classes x y z hx hy hz r
  have hj : j.val<8 := by rcases saved with rfl | rfl | rfl | rfl <;> decide
  have hf := lookupAll_frame classes x y z hx hy hz r j hj
  change emissionRegisters classes[x] classes[y] classes[z] r2 j=_
  by_cases routes : TreeWordRouteStream.routes classes[x] classes[y] classes[z]=true
  · rw [emissionRegisters,if_pos routes]
    rw [TreeWordRouteEmit.framed_frame emitSlots (keep classes[x] classes[y] classes[z]) r2 j]
    · exact hf
    all_goals rcases saved with rfl | rfl | rfl | rfl <;> decide
  · simpa [emissionRegisters,routes] using hf

theorem scratch_clean (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (h3 : r 3=[]) (h4 : r 4=[]) (h5 : r 5=[]) :
    registers classes x y z hx hy hz r 3=[] ∧
    registers classes x y z hx hy hz r 4=[] ∧
    registers classes x y z hx hy hz r 5=[] := by
  let r2 := lookupAll classes x y z hx hy hz r
  have hf (j : Fin 12) (hj : j.val<8) : r2 j=r j := lookupAll_frame classes x y z hx hy hz r j hj
  change emissionRegisters classes[x] classes[y] classes[z] r2 3=[] ∧
    emissionRegisters classes[x] classes[y] classes[z] r2 4=[] ∧
    emissionRegisters classes[x] classes[y] classes[z] r2 5=[]
  by_cases routes : TreeWordRouteStream.routes classes[x] classes[y] classes[z]=true
  · simp [emissionRegisters,routes,TreeWordRouteEmit.framedResult,emitSlots,Function.update]
  · simp [emissionRegisters,routes,hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),h3,h4,h5]

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordRouteProgram
