module
public import QuartetApprox.MinCutWordCapacityData
public import QuartetApprox.MinCutWordAugmentRead
public import QuartetApprox.TreeWordFlag
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionMember
open WordProgram

def readSlots : Fin 2 → Fin 9 := ![3,4]
def compareSlots : Fin 5 → Fin 9 := ![1,4,5,6,7]
def copySlots : Fin 3 → Fin 9 := ![0,3,8]
theorem readSlots_injective : Function.Injective readSlots := by decide
theorem compareSlots_injective : Function.Injective compareSlots := by decide
theorem copySlots_injective : Function.Injective copySlots := by decide
def Clean (r : RegisterFile 8) := r 5=[] ∧ r 6=[] ∧ r 7=[]
def compareProgram := TreeWordFlag.equalProgram compareSlots 2 8
def body := sequence (AugmentRead.program readSlots) compareProgram

def hitCount (a : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if a=x then 1 else 0)+hitCount a xs

theorem hitCount_le_length (a : Nat) (xs : List Nat) : hitCount a xs≤xs.length := by
  induction xs with
  | nil => simp [hitCount]
  | cons x xs ih => simp only [hitCount,List.length_cons]; split_ifs <;> omega

theorem hitCount_positive (a : Nat) (xs : List Nat) : 0 < hitCount a xs ↔ a∈xs := by
  induction xs with
  | nil => simp [hitCount]
  | cons x xs ih =>
    by_cases h : a=x
    · simp [hitCount,h]
    · simp only [hitCount,h,ite_false,Nat.zero_add,ih,List.mem_cons,h,false_or]

/-- One actual membership-scan step decodes a unary label and compares it
with the saved query label. The comparison restores all three work words. -/
theorem body_runs (x a acc S : Nat) (xs : List Nat) (r : RegisterFile 8) (small : WordBound S r)
    (query : r 1=List.replicate a true) (hit : r 2=List.replicate acc true)
    (source : r 3=Capacity.verticesWord (x::xs)) (clean : Clean r) (room : acc+1≤S) :
    body.Runs (90*(S+1)) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=List.replicate (acc+(if a=x then 1 else 0)) true ∧ final 3=Capacity.verticesWord xs ∧
      Clean final ∧ WordBound S final) := by
  have input : r (readSlots 0)=encodeWord (List.replicate x true)++Capacity.verticesWord xs := by
    simpa [readSlots,Capacity.verticesWord] using source
  obtain ⟨first,hfirst,hp⟩ := AugmentRead.read_runs readSlots readSlots_injective (List.replicate x true)
    (Capacity.verticesWord xs) r S small input
  have h1 : first.registers 1=List.replicate a true := (hp.2.2.1 1 (by decide) (by decide)).trans query
  have h2 : first.registers 2=List.replicate acc true := (hp.2.2.1 2 (by decide) (by decide)).trans hit
  have h4 : first.registers 4=List.replicate x true := by simpa [readSlots] using hp.2.1
  have h5 : first.registers 5=[] := (hp.2.2.1 5 (by decide) (by decide)).trans clean.1
  have h6 : first.registers 6=[] := (hp.2.2.1 6 (by decide) (by decide)).trans clean.2.1
  have h7 : first.registers 7=[] := (hp.2.2.1 7 (by decide) (by decide)).trans clean.2.2
  obtain ⟨last,hlast,heq⟩ := TreeWordFlag.eval_equalProgram compareSlots compareSlots_injective 2 8 a x first.registers
    h1 h4 h5 h6 h7
  have hall := sequence_eval (AugmentRead.program readSlots) compareProgram _ _ _ _ _ hfirst hlast
  have outBound : WordBound S last.registers := by
    rw [heq]
    split_ifs
    · exact hp.2.2.2.update _ _ _ _ (by simp only [List.length_cons,h2,List.length_replicate]; omega)
    · exact hp.2.2.2
  have readonly (j : Fin 9) (hj : j≠2) : last.registers j=first.registers j := by
    rw [heq]
    split_ifs
    · exact Function.update_of_ne hj _ _
    · rfl
  have hr : body.Runs (5*(S+1)+TreeWordFlag.equalClock a x+1) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=List.replicate (acc+(if a=x then 1 else 0)) true ∧ final 3=Capacity.verticesWord xs ∧
      Clean final ∧ WordBound S final) := by
    refine ⟨last.mapState .second,?_,?_,?_,?_,?_,?_,outBound⟩
    · simpa only [body,compareProgram,WordProgram.sequence,WordConfig.mapState] using hall
    · exact (readonly 0 (by decide)).trans (hp.2.2.1 0 (by decide) (by decide))
    · exact (readonly 1 (by decide)).trans (hp.2.2.1 1 (by decide) (by decide))
    · by_cases h : a=x <;> simp [WordConfig.mapState,heq,h,Function.update,h2,List.replicate_succ,Nat.add_comm]
    · exact (readonly 3 (by decide)).trans hp.1
    · constructor
      · exact (readonly 5 (by decide)).trans h5
      · constructor
        · exact (readonly 6 (by decide)).trans h6
        · exact (readonly 7 (by decide)).trans h7
  apply hr.mono
  have ha : a≤S := by simpa only [query,List.length_replicate] using small 1
  have hx : x≤S := by simpa only [h4,List.length_replicate] using hp.2.2.2 4
  have clock := TreeWordFlag.equalClock_bound a x
  omega

end QuartetApprox.MinCut.Word.PartitionMember
