module
public import QuartetApprox.TreeWordGlobalInitial
public import QuartetApprox.TreeWordRootedSetup
public import QuartetApprox.TreeWordGlobalLoopsData
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)
set_option maxRecDepth 12000
set_option synthInstance.maxSize 60000

def memory (b L : Nat) := 1000*(b+1)*(L+1)^2
def edgeCount (b : Nat) := 2*b-1

theorem template_edges (b : Nat) (T : Tree Nat) (valid : onLabels b T) : (edgeNames T).length=edgeCount b := by
  have hl : (labels T).length=b := by simpa only [List.length_range] using valid.length_eq
  rw [edgeNames_length,hl]
  rfl
theorem template_memory (b : Nat) (T : Tree Nat) (valid : onLabels b T) (L : Nat) :
    TreeWordCandidate.memory b T L ≤ memory b L := by
  have he : (edgeNames T).length ≤ 2*b := by rw [template_edges b T valid]; unfold edgeCount; omega
  unfold TreeWordCandidate.memory TreeWordCandidate.memoryCoefficient memory
  exact Nat.mul_le_mul_right _ (by omega)
theorem memory_input (b L : Nat) : L ≤ memory b L := by
  have hs := TreeWordCandidate.linear_square L
  have hh : (L+1)^2 ≤ 1000*(b+1)*(L+1)^2 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((L+1)^2) (show 1 ≤ 1000*(b+1) by omega)
  exact (Nat.le_succ L).trans (hs.trans hh)
theorem memory_two (b L : Nat) : 2 ≤ memory b L := by
  have hs := Nat.mul_le_mul_left (1000*(b+1)) (TreeWordCandidate.square_positive L)
  unfold memory
  nlinarith
theorem memory_edgeCount (b L : Nat) : edgeCount b ≤ memory b L := by
  have hs := Nat.mul_le_mul_left (1000*(b+1)) (TreeWordCandidate.square_positive L)
  unfold memory edgeCount
  simp only [Nat.mul_one] at hs
  exact (Nat.sub_le (2*b) 1).trans ((by omega : 2*b ≤ 1000*(b+1)).trans hs)

theorem edge_bound_safe (b R : Nat) :
    TreeWordRootedSetup.ExtraSafe (layout b R) (loop b R) (edgeBound b R) := by
  refine ⟨?_,?_,?_⟩
  · intro i he
    have hv := congrArg Fin.val he
    change 56+width b R=i.val at hv
    have hi := i.isLt
    omega
  · intro i he
    have hv := congrArg Fin.val he
    cases i with
    | inl i =>
      change 56+width b R=coreAddress i at hv
      have hi := coreAddress_bounds i
      omega
    | inr i =>
      change 56+width b R=56+i.val at hv
      have hi := i.isLt
      unfold width at hv
      omega
  · intro i he
    have hv := congrArg Fin.val he
    change 56+width b R=![45,52,53] i at hv
    fin_cases i <;> simp at hv <;> omega

theorem ge56_not_bodyWrites (b R : Nat) (j : Fin (registers b R+1)) (hj : 56 ≤ j.val) : j∉Loops.bodyWrites b R := by
  simp only [Loops.bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem not_bodyWrites_protected (b R : Nat) (j : Fin (registers b R+1)) (hj : j∉Loops.bodyWrites b R) :
    44 ≤ j.val ∧ LoopProtected (layout b R) (loop b R) j ∧ j≠localBuffer b R ∧ j≠anchorBuffer b R := by
  have hh : ¬j.val<44 ∧ j.val≠46 ∧ j.val≠47 ∧ j.val≠48 ∧ j.val≠51 ∧ j.val≠52 ∧ j.val≠53 ∧ j.val≠54 ∧ j.val≠55 := by
    simpa only [Loops.bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and,not_or] using hj
  rcases hh with ⟨h44,h46,h47,h48,h51,h52,h53,h54,h55⟩
  refine ⟨by omega,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun he => h47 (congrArg Fin.val he)
  · exact fun he => h48 (congrArg Fin.val he)
  · intro i he
    have hv := congrArg Fin.val he
    change j.val=i.val at hv
    have hi := i.isLt
    omega
  · exact fun he => h46 (congrArg Fin.val he)
  · exact fun he => h51 (congrArg Fin.val he)
  · exact fun he => h52 (congrArg Fin.val he)
  · exact fun he => h53 (congrArg Fin.val he)
  · exact fun he => h54 (congrArg Fin.val he)
  · exact fun he => h55 (congrArg Fin.val he)

theorem SavedFrame.to_frame {b R : Nat} {final reference : RegisterFile (registers b R)}
    (frame : SavedFrame b R final reference) : StreamFrame (Loops.bodyWrites b R) final reference := by
  intro j hj
  have hp := not_bodyWrites_protected b R j hj
  exact frame j hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

structure Env (b R E n : Nat) (data : Profile) (r : RegisterFile (registers b R)) : Prop where
  profile : r (layout b R).profile=inputCode 3 n data
  bound : r (loop b R 0)=unary n
  one : r (layout b R).one=unary 1
  two : r (layout b R).two=unary 2
  edges : r (edgeBound b R)=unary E

theorem Env.of_ready {b R E n : Nat} {data : Profile} {r : RegisterFile (registers b R)}
    (h : TreeWordRootedSetup.Ready (layout b R) (loop b R) (edgeBound b R) E n data r) : Env b R E n data r :=
  ⟨h.profile,h.bound,h.one,h.two,h.edges⟩

theorem Env.frame {b R E n : Nat} {data : Profile} {reference final : RegisterFile (registers b R)}
    (env : Env b R E n data reference) (frame : StreamFrame (Loops.bodyWrites b R) final reference) : Env b R E n data final := by
  have h0 : (layout b R).profile∉Loops.bodyWrites b R := by
    change ¬((layout b R).profile∈Loops.bodyWrites b R)
    simp only [Loops.bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and]
    change ¬(44<44 ∨ 44=46 ∨ 44=47 ∨ 44=48 ∨ 44=51 ∨ 44=52 ∨ 44=53 ∨ 44=54 ∨ 44=55)
    decide
  have hbound : loop b R 0∉Loops.bodyWrites b R := by
    simp only [Loops.bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and]
    change ¬(45<44 ∨ 45=46 ∨ 45=47 ∨ 45=48 ∨ 45=51 ∨ 45=52 ∨ 45=53 ∨ 45=54 ∨ 45=55)
    decide
  have h1 : (layout b R).one∉Loops.bodyWrites b R := by
    simp only [Loops.bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and]
    change ¬(49<44 ∨ 49=46 ∨ 49=47 ∨ 49=48 ∨ 49=51 ∨ 49=52 ∨ 49=53 ∨ 49=54 ∨ 49=55)
    decide
  have h2 : (layout b R).two∉Loops.bodyWrites b R := by
    simp only [Loops.bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and]
    change ¬(50<44 ∨ 50=46 ∨ 50=47 ∨ 50=48 ∨ 50=51 ∨ 50=52 ∨ 50=53 ∨ 50=54 ∨ 50=55)
    decide
  exact ⟨(frame _ h0).trans env.profile,(frame _ hbound).trans env.bound,(frame _ h1).trans env.one,
    (frame _ h2).trans env.two,(frame _ (ge56_not_bodyWrites b R _ (by change 56 ≤ 56+width b R; omega))).trans env.edges⟩

end QuartetApprox.TreeWordGlobal
