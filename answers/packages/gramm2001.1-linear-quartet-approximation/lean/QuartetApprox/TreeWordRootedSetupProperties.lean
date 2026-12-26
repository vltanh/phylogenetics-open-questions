module
public import QuartetApprox.TreeWordRootedSetupRuns
@[expose] public section
namespace QuartetApprox.TreeWordRootedSetup
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)

structure Ready {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) (Ereg : Fin (K+1))
    (E n : Nat) (data : Profile) (r : RegisterFile K) : Prop where
  source : r 0=inputCode 3 n data
  profile : r l.profile=inputCode 3 n data
  bound : r (loop 0)=unary n
  one : r l.one=unary 1
  two : r l.two=unary 2
  edges : r Ereg=unary E
  anchors : ∀ i,r (l.anchor i)=unary i.val

theorem prepared_profile {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop)
    (r : RegisterFile K) (n : Nat) (data : Profile) :
    preparedRegisters l loop r n data l.profile=r (l.slot 0) := by
  have h18 : l.profile≠l.slot 18 := h.core_outside 0 18
  have h13 : l.profile≠l.slot 13 := h.core_outside 0 13
  have hl : l.profile≠loop 0 := (g.outside_saved 0 (.inl 0)).symm
  simp [preparedRegisters,copyRegisters,profileSlots,headerCopySlots,Function.update,h18,h13,hl]

theorem setup_frame {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1))
    (Ereg : Fin (K+1)) (E n : Nat) (data : Profile) :
    StreamFrame (writes l loop Ereg) (setupRegisters l loop Ereg E n data) (initialRegisters (inputCode 3 n data)) := by
  intro j outside
  have sep : (j∉prepareWrites l loop ∧ j∉({l.one,l.two,Ereg} : Finset (Fin (K+1)))) ∧
      j∉Finset.univ.image l.anchor := by
    simpa only [writes,Finset.mem_union,not_or] using outside
  have nums : j≠l.one ∧ j≠l.two ∧ j≠Ereg := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using sep.1.2
  unfold setupRegisters
  rw [seedRegisters_frame l _ _ j (by
    intro i _ same; exact sep.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,same.symm⟩)),
    constants_frame l Ereg E _ j nums.1 nums.2.1 nums.2.2]
  exact preparedRegisters_frame l loop _ n data j sep.1.1

theorem zero_outside {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop) (zero : l.slot 0=0)
    (Ereg : Fin (K+1)) (safe : ExtraSafe l loop Ereg) : 0∉writes l loop Ereg := by
  have noPrefix (i : Fin 32) (hi : i≠0) : (0 : Fin (K+1))≠l.slot i := by
    rw [← zero]; exact h.slot_injective.ne hi.symm
  have noCore (i : Fin 7) : (0 : Fin (K+1))≠l.core i := by
    rw [← zero]; exact (h.core_outside i 0).symm
  have noLoop : (0 : Fin (K+1))≠loop 0 := by rw [← zero]; exact (g.outside_prefix 0 0).symm
  have noE : (0 : Fin (K+1))≠Ereg := by rw [← zero]; exact (safe.outside_prefix 0).symm
  have noAnchor (i : Fin b) : l.anchor i≠(0 : Fin (K+1)) := by rw [← zero]; exact h.anchor_outside i 0
  simp only [writes,prepareWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_image,Finset.mem_univ,true_and,not_or,not_exists]
  exact ⟨⟨⟨noCore 0,noPrefix 12 (by decide),noPrefix 18 (by decide),noPrefix 13 (by decide),noLoop⟩,
    noCore 4,noCore 5,noE⟩,noAnchor⟩

theorem setup_ready {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop) (zero : l.slot 0=0)
    (Ereg : Fin (K+1)) (safe : ExtraSafe l loop Ereg) (E n : Nat) (data : Profile) :
    Ready l loop Ereg E n data (setupRegisters l loop Ereg E n data) := by
  let prep := preparedRegisters l loop (initialRegisters (K := K) (inputCode 3 n data)) n data
  have coreRead (i : Fin 7) : setupRegisters l loop Ereg E n data (l.core i)=constantRegisters l Ereg E prep (l.core i) :=
    seedRegisters_frame l _ _ _ (fun j _ => (h.anchor_core_ne j i).symm)
  have profileRead : setupRegisters l loop Ereg E n data l.profile=constantRegisters l Ereg E prep l.profile := coreRead 0
  have oneRead : setupRegisters l loop Ereg E n data l.one=constantRegisters l Ereg E prep l.one := coreRead 4
  have twoRead : setupRegisters l loop Ereg E n data l.two=constantRegisters l Ereg E prep l.two := coreRead 5
  have boundRead : setupRegisters l loop Ereg E n data (loop 0)=constantRegisters l Ereg E prep (loop 0) :=
    seedRegisters_frame l _ _ _ (fun j _ => g.outside_saved 0 (.inr j))
  have edgeRead : setupRegisters l loop Ereg E n data Ereg=constantRegisters l Ereg E prep Ereg :=
    seedRegisters_frame l _ _ _ (fun j _ => safe.outside_saved (.inr j))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (setup_frame l loop Ereg E n data 0 (zero_outside l h loop g zero Ereg safe)).trans (by simp [initialRegisters])
  · rw [profileRead,constants_frame l Ereg E prep l.profile (h.core_ne 0 4 (by decide))
      (h.core_ne 0 5 (by decide)) (safe.outside_saved (.inl 0)).symm]
    dsimp only [prep]
    rw [prepared_profile l h loop g]
    simp [initialRegisters,zero]
  · rw [boundRead,constants_frame l Ereg E prep (loop 0) (g.outside_saved 0 (.inl 4))
      (g.outside_saved 0 (.inl 5)) (safe.outside_loop 0).symm]
    exact Function.update_self _ _ _
  · rw [oneRead]
    have h12 : l.one≠l.two := h.core_ne 4 5 (by decide)
    have h1E : l.one≠Ereg := (safe.outside_saved (.inl 4)).symm
    simp only [constantRegisters,Function.update_of_ne h1E,Function.update_of_ne h12,Function.update_self]
  · rw [twoRead]
    have h2E : l.two≠Ereg := (safe.outside_saved (.inl 5)).symm
    simp only [constantRegisters,Function.update_of_ne h2E,Function.update_self]
  · rw [edgeRead]; exact Function.update_self _ _ _
  · intro i
    simp only [setupRegisters,seedRegisters_anchor l h,List.mem_finRange,ite_true]

end QuartetApprox.TreeWordRootedSetup
