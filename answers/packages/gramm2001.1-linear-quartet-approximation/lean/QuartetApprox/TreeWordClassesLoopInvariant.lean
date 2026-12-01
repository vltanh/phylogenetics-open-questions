module
public import QuartetApprox.TreeWordClassesLoopData
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)

def LoopInvariant {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1))
    (f : Nat → Fin 3) (n S : Nat) (reference : RegisterFile K) (cursor : Nat) (r : RegisterFile K) : Prop :=
  WordBound S r ∧ r l.acc=(classPrefix f cursor).reverse ∧ LoopFrame l slot r reference ∧ cursor≤n

theorem LoopFrame.refl {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1)) (r : RegisterFile K) :
    LoopFrame l slot r r := fun _ _ => rfl

theorem LoopFrame.update {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    {r reference : RegisterFile K} (frame : LoopFrame l slot r reference) (q : Fin (K+1)) (word : List Bool)
    (outside : ∀ j,LoopProtected l slot j → j≠q) : LoopFrame l slot (Function.update r q word) reference := by
  intro j hj
  rw [Function.update_of_ne (outside j hj)]
  exact frame j hj

theorem LoopFrame.after_leaf {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    {r middle reference : RegisterFile K} (frame : LoopFrame l slot r reference)
    (leafFrame : FrameExceptAcc l middle r) : LoopFrame l slot middle reference := by
  intro j hj
  exact (leafFrame j hj.1 hj.2.2.1).trans (frame j hj)

theorem rangeSetup_bound {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1))
    (n S : Nat) (r : RegisterFile K) (size : WordBound S r) (hn : n≤S) :
    WordBound S (rangeSetupRegisters slot l.current n r) := by
  unfold rangeSetupRegisters rangeSetupFrame
  exact (((size.update S r (slot 1) [] (by simp)).update S _ l.current [] (by simp)).update S _ (slot 2) [] (by simp)).update
    S _ (slot 1) (unary n) (by simpa only [unary,List.length_replicate] using hn)

theorem rangeSetup_frame {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1))
    (n : Nat) (r : RegisterFile K) : LoopFrame l slot (rangeSetupRegisters slot l.current n r) r := by
  apply LoopFrame.update _ (slot 1) (unary n) (fun _ hj => hj.2.2.2.1)
  apply LoopFrame.update _ (slot 2) [] (fun _ hj => hj.2.2.2.2)
  apply LoopFrame.update _ l.current [] (fun _ hj => hj.2.1)
  apply LoopFrame.update _ (slot 1) [] (fun _ hj => hj.2.2.2.1)
  exact LoopFrame.refl l slot r

theorem rangeSetup_invariant {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (slot : Fin 3 → Fin (K+1)) (g : LoopWellFormed l slot)
    (f : Nat → Fin 3) (n S : Nat) (r : RegisterFile K) (size : WordBound S r) (hn : n≤S) (acc : r l.acc=[]) :
    LoopInvariant l slot f n S r 0 (rangeSetupRegisters slot l.current n r) := by
  refine ⟨rangeSetup_bound l slot n S r size hn,?_,rangeSetup_frame l slot n r,Nat.zero_le _⟩
  simp only [classPrefix_zero,List.reverse_nil]
  unfold rangeSetupRegisters rangeSetupFrame
  rw [Function.update_of_ne (g.acc_ne 1),Function.update_of_ne (g.acc_ne 2),
    Function.update_of_ne (show l.acc≠l.current from h.core_ne 6 1 (by decide)),Function.update_of_ne (g.acc_ne 1)]
  exact acc

end QuartetApprox.TreeWordClasses
