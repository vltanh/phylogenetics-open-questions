module
public import QuartetApprox.TreeWordRouteLocal
@[expose] public section
namespace QuartetApprox.TreeWordRouteProgram
open WordProgram
open TreeWordRelabel (unary)
variable {K : Nat}
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

noncomputable def framedRegisters (slot : Fin 12 → Fin (K+1)) (classes : List (Fin 3))
    (x y z : Nat) (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length) (r : RegisterFile K) :=
  Function.extend slot (registers classes x y z hx hy hz (fun i => r (slot i))) r

theorem route_runs_saved (slot : Fin 12 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile K) (S : Nat) (hsize : ∀ i,i≠6 → (r (slot i)).length ≤ S)
    (array : r (slot 7)=encodeWords (TreeWordClassAt.words classes))
    (h0 : r (slot 0)=unary x) (h1 : r (slot 1)=unary y) (h2 : r (slot 2)=unary z)
    (h3 : r (slot 3)=[]) (h4 : r (slot 4)=[]) (h5 : r (slot 5)=[]) :
    (program.mapRegisters slot).Runs (310*(S+1)) r
      (fun final => final=framedRegisters slot classes x y z hx hy hz r) := by
  let small : RegisterFile 11 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := route_runs_local classes x y z hx hy hz small S hsize array h0 h1 h2 h3 h4 h5
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hh := eval_mapRegisters program slot hi r (310*(S+1)) ⟨program.start,small⟩
  rw [he,Option.map_some] at hh
  refine ⟨final.mapRegisters slot r,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hembed] using hh
  · exact congrArg (fun words => Function.extend slot words r) hpost

theorem framed_value (slot : Fin 12 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile K) (j : Fin 12) :
    framedRegisters slot classes x y z hx hy hz r (slot j)=
      registers classes x y z hx hy hz (fun i => r (slot i)) j :=
  hi.extend_apply _ _ j

theorem framed_outside (slot : Fin 12 → Fin (K+1))
    (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile K) (j : Fin (K+1)) (outside : ¬∃ i,slot i=j) :
    framedRegisters slot classes x y z hx hy hz r j=r j :=
  Function.extend_apply' _ _ _ outside

theorem framed_accumulator (slot : Fin 12 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile K) (h0 : r (slot 0)=unary x) (h1 : r (slot 1)=unary y) (h2 : r (slot 2)=unary z) :
    framedRegisters slot classes x y z hx hy hz r (slot 6)=
      (requestBits (TreeWordRouteStream.finiteRoute classes[x] classes[y] classes[z] ⟨x,y,z,1⟩)).reverse++r (slot 6) := by
  rw [framed_value slot hi]
  exact accumulator classes x y z hx hy hz (fun i => r (slot i)) h0 h1 h2

end QuartetApprox.TreeWordRouteProgram
