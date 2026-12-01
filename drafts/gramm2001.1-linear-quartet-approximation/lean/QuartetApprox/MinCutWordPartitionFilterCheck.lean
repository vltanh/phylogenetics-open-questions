module
public import QuartetApprox.MinCutWordPartitionMember
public import QuartetApprox.MinCutWordPartitionPresence
public import QuartetApprox.MinCutWordPartitionEmit
public import QuartetApprox.MinCutWordCapacityDecode
public import QuartetApprox.MinCutWordInitializeRepeatRun
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionFilter
open WordProgram

def endpoint (q : Request Nat) : Fin 3 → Nat := ![q.close₁,q.close₂,q.far]
def querySlot (i : Fin 3) : Fin 21 := ⟨6+i.val,by omega⟩
theorem querySlot_ne (i : Fin 3) (j : Fin 21) (h : j.val<6 ∨ 8<j.val) : querySlot i≠j := by
  intro he
  have hv := congrArg Fin.val he
  simp only [querySlot] at hv
  omega

def memberSlots (i : Fin 3) : Fin 9 → Fin 21 := ![0,querySlot i,10,11,12,13,14,15,16]
theorem memberSlots_injective (i : Fin 3) : Function.Injective (memberSlots i) := by
  fin_cases i <;> decide

def Base (vs : List Nat) (q : Request Nat) (tail : List (Request Nat)) (acc : List Bool)
    (S : Nat) (r : RegisterFile 20) : Prop :=
  r 0=Capacity.verticesWord vs ∧ r 3=Capacity.requestsWord tail ∧
  r 4=(TreeWordLocalInput.requestWord q).reverse ∧
  (∀ i : Fin 3,r (querySlot i)=List.replicate (endpoint q i) true) ∧
  r 20=acc ∧ WordBound S r

def check (i : Fin 3) := PartitionMember.program.mapRegisters (memberSlots i)
def test (i : Fin 3) {Q : Type} (yes : WordProgram 20 Q) :=
  sequence (check i) (PartitionPresence.program 10 yes (haltProgram 20))

theorem check_runs (i : Fin 3) (vs : List Nat) (q : Request Nat) (tail : List (Request Nat))
    (acc : List Bool) (S : Nat) (r : RegisterFile 20) (base : Base vs q tail acc S r) :
    (check i).Runs (150*(S+1)^2) r (fun final => Base vs q tail acc S final ∧
      final 10=List.replicate (PartitionMember.hitCount (endpoint q i) vs) true) := by
  obtain ⟨last,he,hp⟩ := PartitionMember.program_runs_saved (memberSlots i) (memberSlots_injective i)
    vs (endpoint q i) S r (fun j => base.2.2.2.2.2 (memberSlots i j)) base.1 (base.2.2.2.1 i)
  have outside (j : Fin 21) (hj : j≠0) (hquery : j≠querySlot i) (hprivate : j.val<10 ∨ 16<j.val) :
      last.registers j=r j := by
    apply hp.2.2.2.2.2 j
    intro ⟨k,hk⟩
    fin_cases k <;> simp [memberSlots] at hk
    all_goals first | exact hj hk.symm | exact hquery hk.symm | omega
  have queries (j : Fin 3) : last.registers (querySlot j)=r (querySlot j) := by
    by_cases hji : j=i
    · subst j; exact hp.2.1
    · apply outside _ (querySlot_ne j 0 (by decide))
        (by intro h; have := congrArg Fin.val h; simp [querySlot] at this; exact hji (Fin.ext (by omega)))
      left; simp [querySlot]; omega
  refine ⟨last,he,⟨hp.1.trans base.1,?_,?_,?_,?_,?_⟩,hp.2.2.1⟩
  · exact (outside 3 (by decide) ((querySlot_ne i 3 (by decide)).symm) (by decide)).trans base.2.1
  · exact (outside 4 (by decide) ((querySlot_ne i 4 (by decide)).symm) (by decide)).trans base.2.2.1
  · intro j; exact (queries j).trans (base.2.2.2.1 j)
  · exact (outside 20 (by decide) ((querySlot_ne i 20 (by decide)).symm) (by decide)).trans base.2.2.2.2.1
  · exact InitializeRepeat.framed_bound (memberSlots i) r last.registers S
      base.2.2.2.2.2 hp.2.2.2.2.1 hp.2.2.2.2.2

theorem test_runs {Q : Type} (i : Fin 3) (yes : WordProgram 20 Q) (T : Nat) (hT : 1≤T)
    (vs : List Nat) (q : Request Nat) (tail : List (Request Nat)) (acc : List Bool) (S : Nat)
    (r : RegisterFile 20) (base : Base vs q tail acc S r) (post : RegisterFile 20 → Prop)
    (hy : endpoint q i∈vs → ∀ r,Base vs q tail acc S r → yes.Runs T r post)
    (hn : endpoint q i∉vs → ∀ r,Base vs q tail acc S r → post r) :
    (test i yes).Runs (150*(S+1)^2+T+5) r post := by
  have hbudget : 150*(S+1)^2+(T+4)+1=150*(S+1)^2+T+5 := by omega
  rw [← hbudget]
  apply runs_sequence (check i) (PartitionPresence.program 10 yes (haltProgram 20)) (150*(S+1)^2) (T+4) r post
  apply (check_runs i vs q tail acc S r base).post
  intro first hp
  apply PartitionPresence.program_runs 10 yes (haltProgram 20) T first post
  · intro present
    have nonzero : 0<PartitionMember.hitCount (endpoint q i) vs := by
      rw [hp.2] at present
      have nz : PartitionMember.hitCount (endpoint q i) vs≠0 := by simpa only [ne_eq,List.replicate_eq_nil_iff] using present
      omega
    exact hy ((PartitionMember.hitCount_positive _ _).1 nonzero) first hp.1
  · intro absent
    have zero : PartitionMember.hitCount (endpoint q i) vs=0 := by
      simpa only [hp.2,List.replicate_eq_nil_iff] using absent
    have notMem : endpoint q i∉vs := by
      intro mem; have := (PartitionMember.hitCount_positive _ _).2 mem; omega
    exact (show (haltProgram 20).Runs 1 first post from ⟨⟨(),first⟩,rfl,hn notMem first hp.1⟩).mono hT

end QuartetApprox.MinCut.Word.PartitionFilter
