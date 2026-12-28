module
public import QuartetApprox.TreeWordRouteFrame
@[expose] public section
namespace QuartetApprox.TreeWordRouteProgram
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

theorem lookupAll_bound_except (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (S : Nat) (hsize : ∀ i,i≠6 → (r i).length ≤ S)
    (array : r 7=encodeWords (TreeWordClassAt.words classes)) :
    ∀ i,i≠6 → (lookupAll classes x y z hx hy hz r i).length ≤ S := by
  let r0 := lookupRegisters 0 classes x hx r
  let r1 := lookupRegisters 1 classes y hy r0
  have frame0 := lookup_frame 0 classes x hx r (7 : Fin 12) (by decide)
  have size0 : ∀ i,i≠6 → (r0 i).length ≤ S :=
    TreeWordClassAt.registers_bound_except (lookupSlots 0) (lookupSlots_injective 0)
      classes x hx r S 6 (by decide) hsize array
  have array0 : r0 7=encodeWords (TreeWordClassAt.words classes) := frame0.trans array
  have size1 : ∀ i,i≠6 → (r1 i).length ≤ S :=
    TreeWordClassAt.registers_bound_except (lookupSlots 1) (lookupSlots_injective 1)
      classes y hy r0 S 6 (by decide) size0 array0
  have array1 : r1 7=encodeWords (TreeWordClassAt.words classes) :=
    (lookup_frame 1 classes y hy r0 7 (by decide)).trans array0
  exact TreeWordClassAt.registers_bound_except (lookupSlots 2) (lookupSlots_injective 2)
    classes z hz r1 S 6 (by decide) size1 array1

theorem emission_bound_except (a b c : Fin 3) (r : RegisterFile 11) (S : Nat)
    (hsize : ∀ i,i≠6 → (r i).length ≤ S) :
    ∀ i,i≠6 → (emissionRegisters a b c r i).length ≤ S := by
  intro i hi6
  by_cases routes : TreeWordRouteStream.routes a b c=true
  · rw [emissionRegisters,ite_eq_left routes]
    by_cases hi3 : i=3
    · subst i
      simp [TreeWordRouteEmit.framedResult,emitSlots,Function.update]
    by_cases hi4 : i=4
    · subst i
      simp [TreeWordRouteEmit.framedResult,emitSlots,Function.update]
    by_cases hi5 : i=5
    · subst i
      simp [TreeWordRouteEmit.framedResult,emitSlots,Function.update]
    simpa [TreeWordRouteEmit.framedResult,emitSlots,Function.update,hi3,hi4,hi5,hi6]
      using hsize i hi6
  · simpa [emissionRegisters,routes] using hsize i hi6

theorem registers_bound_except (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (S : Nat) (hsize : ∀ i,i≠6 → (r i).length ≤ S)
    (array : r 7=encodeWords (TreeWordClassAt.words classes)) :
    ∀ i,i≠6 → (registers classes x y z hx hy hz r i).length ≤ S :=
  emission_bound_except classes[x] classes[y] classes[z] _ S
    (lookupAll_bound_except classes x y z hx hy hz r S hsize array)

theorem framed_bound_except {K : Nat} (slot : Fin 12 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile K) (S : Nat) (hsize : ∀ i,i≠6 → (r (slot i)).length ≤ S)
    (array : r (slot 7)=encodeWords (TreeWordClassAt.words classes)) (i : Fin 12) (hi6 : i≠6) :
    (framedRegisters slot classes x y z hx hy hz r (slot i)).length ≤ S := by
  rw [framed_value slot hi]
  exact registers_bound_except classes x y z hx hy hz (fun i => r (slot i)) S hsize array i hi6

end QuartetApprox.TreeWordRouteProgram
