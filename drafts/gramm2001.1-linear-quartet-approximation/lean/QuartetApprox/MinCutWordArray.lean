module
public import QuartetApprox.MinCutWordAdd
public import QuartetApprox.MachineWordArrayGet
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram
variable {K : Nat}

def reverseSlots (slot : Fin 6 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![4,3] i)

theorem reverseSlots_injective (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (reverseSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- A saved encoded array and saved unary index yield the selected word in its
original order. Slots0/1 are preserved,2/4/5 are work, and3 is the result. -/
def arrayProgram (slot : Fin 6 → Fin (K+1)) :=
  sequence (WordArrayGet.program slot) (addProgram (reverseSlots slot))

noncomputable def arrayRegisters (slot : Fin 6 → Fin (K+1)) (after : List (List Bool))
    (word : List Bool) (r : RegisterFile K) :=
  moveRegisters (reverseSlots slot) word.reverse [] (WordArrayGet.outputRegisters slot after word r)

def arrayClock (slot : Fin 6 → Fin (K+1)) (before after : List (List Bool))
    (word : List Bool) (r : RegisterFile K) :=
  WordArrayGet.lookupClock slot before after word r+2*word.length+3

theorem eval_array (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (word : List Bool) (r : RegisterFile K)
    (ha : r (slot 0)=encodeWords (before++word::after))
    (hindex : r (slot 1)=List.replicate before.length true) :
    (arrayProgram slot).eval (arrayClock slot before after word r) ⟨(arrayProgram slot).start,r⟩=
      some ⟨.second .halt,arrayRegisters slot after word r⟩ := by
  let got := WordArrayGet.outputRegisters slot after word r
  have hget := WordArrayGet.eval_get slot hi before after word r ha hindex
  have hvalue : got (slot 4)=word.reverse := WordArrayGet.output_value slot hi after word r
  have hzero : got (slot 3)=[] := by
    have he := (WordArrayGet.readSlots_injective slot hi).extend_apply
      ![encodeWords after,[],word.reverse] (WordArrayGet.frame slot r) 1
    simpa [got,WordArrayGet.outputRegisters,WordArrayGet.readSlots] using he
  have hmove := eval_move (reverseSlots slot) (reverseSlots_injective slot hi) word.reverse [] got
    (by simpa [reverseSlots] using hvalue) (by simpa [reverseSlots] using hzero)
  have hall := sequence_eval (WordArrayGet.program slot) (addProgram (reverseSlots slot))
    _ _ _ _ _ hget hmove
  simpa only [arrayProgram,arrayClock,WordProgram.sequence,WordConfig.mapState,got,List.length_reverse,Nat.add_assoc,
    show (2:Nat)+1=3 by omega,arrayRegisters] using hall

theorem array_value (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (word : List Bool) (r : RegisterFile K) :
    arrayRegisters slot after word r (slot 3)=word := by
  simp [arrayRegisters,moveRegisters,reverseSlots,Function.update,hi.eq_iff]

theorem array_frame (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (word : List Bool) (r : RegisterFile K)
    (j : Fin (K+1)) (h2 : j≠slot 2) (h3 : j≠slot 3) (h4 : j≠slot 4) (h5 : j≠slot 5) :
    arrayRegisters slot after word r j=r j := by
  simpa [arrayRegisters,moveRegisters,reverseSlots,Function.update,h3,h4] using
    WordArrayGet.output_frame slot hi after word r j h2 h3 h4 h5

theorem arrayClock_linear (slot : Fin 6 → Fin (K+1)) (before after : List (List Bool))
    (word : List Bool) (r : RegisterFile K) (S : Nat) (size : ∀ i,(r i).length≤S)
    (ha : r (slot 0)=encodeWords (before++word::after)) :
    arrayClock slot before after word r≤33*(S+1) := by
  have hg := WordArrayGet.lookupClock_linear slot before after word r S size ha
  have hl := size (slot 0)
  rw [ha] at hl
  simp only [encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length] at hl
  unfold arrayClock
  omega

theorem array_tail (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (word : List Bool) (r : RegisterFile K) :
    arrayRegisters slot after word r (slot 2)=encodeWords after := by
  have he := (WordArrayGet.readSlots_injective slot hi).extend_apply
    ![encodeWords after,[],word.reverse] (WordArrayGet.frame slot r) 0
  simpa [arrayRegisters,moveRegisters,reverseSlots,Function.update,hi.eq_iff,
    WordArrayGet.outputRegisters,WordArrayGet.readSlots] using he

theorem array_clear_value (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (word : List Bool) (r : RegisterFile K) :
    arrayRegisters slot after word r (slot 4)=[] := by
  simp [arrayRegisters,moveRegisters,reverseSlots,Function.update,hi.eq_iff]

theorem array_clear_temp (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (word : List Bool) (r : RegisterFile K) :
    arrayRegisters slot after word r (slot 5)=[] := by
  have hn : ¬∃ i,WordArrayGet.readSlots slot i=slot 5 := by
    rintro ⟨i,he⟩
    fin_cases i <;> simp [WordArrayGet.readSlots,hi.eq_iff] at he
  have he := Function.extend_apply' (f := WordArrayGet.readSlots slot)
    ![encodeWords after,[],word.reverse] (WordArrayGet.frame slot r) (slot 5) hn
  simpa [arrayRegisters,moveRegisters,reverseSlots,Function.update,hi.eq_iff,
    WordArrayGet.outputRegisters,WordArrayGet.frame,copyRegisters,WordArrayGet.indexSlots,
    WordArrayGet.arraySlots] using he

/-- Read-only lookup never increases the caller's maximum word length. -/
theorem arrayRegisters_size (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (word : List Bool) (r : RegisterFile K) (S : Nat)
    (size : ∀ i,(r i).length≤S) (ha : r (slot 0)=encodeWords (before++word::after)) :
    ∀ i,(arrayRegisters slot after word r i).length≤S := by
  have hl := size (slot 0)
  rw [ha] at hl
  simp only [encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length] at hl
  intro i
  by_cases h2 : i=slot 2
  · subst i
    rw [array_tail slot hi]
    omega
  by_cases h3 : i=slot 3
  · subst i
    rw [array_value slot hi]
    omega
  by_cases h4 : i=slot 4
  · subst i
    rw [array_clear_value slot hi]
    simp
  by_cases h5 : i=slot 5
  · subst i
    rw [array_clear_temp slot hi]
    simp
  rw [array_frame slot hi after word r i h2 h3 h4 h5]
  exact size i

theorem eval_array_linear (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (word : List Bool) (r : RegisterFile K) (S : Nat)
    (size : ∀ i,(r i).length≤S) (ha : r (slot 0)=encodeWords (before++word::after))
    (hindex : r (slot 1)=List.replicate before.length true) :
    (arrayProgram slot).eval (33*(S+1)) ⟨(arrayProgram slot).start,r⟩=
      some ⟨.second .halt,arrayRegisters slot after word r⟩ := by
  have he := eval_array slot hi before after word r ha hindex
  have hb := arrayClock_linear slot before after word r S size ha
  have hp := (arrayProgram slot).eval_add_fuel _ (33*(S+1)-arrayClock slot before after word r) _ _ he
  simpa only [Nat.add_sub_of_le hb] using hp

end QuartetApprox.MinCut.Word
