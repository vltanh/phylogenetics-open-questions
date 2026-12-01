module
public import QuartetApprox.TreeWordRouteFidelity
public import QuartetApprox.TreeWordClassLocal
@[expose] public section
namespace QuartetApprox.TreeWordRouteProgram
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

theorem lookup_not_acc (i : Fin 3) (j : Fin 6) : lookupSlots i j≠6 := by
  fin_cases i <;> fin_cases j <;> decide

theorem emission_runs_local (a b c : Fin 3) (r : RegisterFile 11) (S : Nat)
    (hsize : ∀ i,i≠6 → (r i).length ≤ S) (h3 : r 3=[]) (h4 : r 4=[]) (h5 : r 5=[]) :
    (emission a b c).Runs (200*(S+1)) r (fun final => final=emissionRegisters a b c r) := by
  by_cases routes : TreeWordRouteStream.routes a b c=true
  · simpa only [emission,emissionRegisters,routes,ite_true] using
      TreeWordRouteEmit.record_runs_saved emitSlots emitSlots_injective (keep a b c) r S
        (hsize 0 (by decide)) (hsize 1 (by decide)) (hsize 2 (by decide)) h3 h4 h5
  · have he : (emission a b c).eval 1 ⟨(emission a b c).start,r⟩=
        some ⟨(emission a b c).start,r⟩ := by simp [emission,routes,eval,step]
    have h : (emission a b c).Runs 1 r (fun final => final=emissionRegisters a b c r) :=
      ⟨⟨(emission a b c).start,r⟩,he,by simp [emissionRegisters,routes]⟩
    exact h.mono (by omega)

/-- A streaming router's time is independent of its existing output length;
only source labels, the class array and its actual work registers are read. -/
theorem route_runs_local (classes : List (Fin 3)) (x y z : Nat)
    (hx : x<classes.length) (hy : y<classes.length) (hz : z<classes.length)
    (r : RegisterFile 11) (S : Nat) (hsize : ∀ i,i≠6 → (r i).length ≤ S)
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
  have size0 : ∀ i,i≠6 → (r0 i).length ≤ S :=
    TreeWordClassAt.registers_bound_except (lookupSlots 0) (lookupSlots_injective 0)
      classes x hx r S 6 (by decide) hsize array
  have array0 : r0 7=encodeWords (TreeWordClassAt.words classes) := (frame0 7 (by decide)).trans array
  have size1 : ∀ i,i≠6 → (r1 i).length ≤ S :=
    TreeWordClassAt.registers_bound_except (lookupSlots 1) (lookupSlots_injective 1)
      classes y hy r0 S 6 (by decide) size0 array0
  have array1 : r1 7=encodeWords (TreeWordClassAt.words classes) := (frame1 7 (by decide)).trans array
  have size2 : ∀ i,i≠6 → (r2 i).length ≤ S :=
    TreeWordClassAt.registers_bound_except (lookupSlots 2) (lookupSlots_injective 2)
      classes z hz r1 S 6 (by decide) size1 array1
  have he0 : (classify 0).eval (35*(S+1)) ⟨(classify 0).start,r⟩=
      some ⟨.second (.done classes[x]),r0⟩ :=
    TreeWordClassAt.eval_at_local (lookupSlots 0) (lookupSlots_injective 0) classes x hx r S
      (fun i => hsize _ (lookup_not_acc 0 i)) array h0
  have he1 : (classify 1).eval (35*(S+1)) ⟨(classify 1).start,r0⟩=
      some ⟨.second (.done classes[y]),r1⟩ :=
    TreeWordClassAt.eval_at_local (lookupSlots 1) (lookupSlots_injective 1) classes y hy r0 S
      (fun i => size0 _ (lookup_not_acc 1 i)) array0 ((frame0 1 (by decide)).trans h1)
  have he2 : (classify 2).eval (35*(S+1)) ⟨(classify 2).start,r1⟩=
      some ⟨.second (.done classes[z]),r2⟩ :=
    TreeWordClassAt.eval_at_local (lookupSlots 2) (lookupSlots_injective 2) classes z hz r1 S
      (fun i => size1 _ (lookup_not_acc 2 i)) array1 ((frame1 2 (by decide)).trans h2)
  have hem := emission_runs_local classes[x] classes[y] classes[z] r2 S size2
    ((frame2 3 (by decide)).trans h3) ((frame2 4 (by decide)).trans h4) ((frame2 5 (by decide)).trans h5)
  have hthird := runs_branch (classify 2) (fun q => emission classes[x] classes[y] (decoded q))
    (35*(S+1)) (200*(S+1)) r1 ⟨.second (.done classes[z]),r2⟩ _ he2 hem
  have hsecond := runs_branch (classify 1) (fun q => third classes[x] (decoded q))
    (35*(S+1)) (35*(S+1)+200*(S+1)+1) r0 ⟨.second (.done classes[y]),r1⟩ _ he1 hthird
  have hwhole := runs_branch (classify 0) (fun q => second (decoded q))
    (35*(S+1)) (35*(S+1)+(35*(S+1)+200*(S+1)+1)+1) r
      ⟨.second (.done classes[x]),r0⟩ _ he0 hsecond
  exact hwhole.mono (by omega)

end QuartetApprox.TreeWordRouteProgram
