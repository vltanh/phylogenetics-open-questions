module
public import QuartetApprox.TreeWordFiniteDecode
public import QuartetApprox.MachineWordArrayGet
@[expose] public section
namespace QuartetApprox.TreeWordClassify
open WordProgram
open TreeWordRelabel (unary)
variable {K : Nat}

/-- The fixed finite control reads a label's unary class from the literal
self-delimiting class array. The array and label register are read-only. -/
def program (k : Nat) (slot : Fin 6 → Fin (K+1)) :=
  sequence (WordArrayGet.program slot) (TreeWordFiniteDecode.program k (slot 4))

noncomputable def registers (slot : Fin 6 → Fin (K+1)) (after : List (List Bool))
    (value : Nat) (r : RegisterFile K) :=
  Function.update (WordArrayGet.outputRegisters slot after (unary value) r) (slot 4) []

theorem eval_classify (k : Nat) (slot : Fin 6 → Fin (K+1))
    (hi : Function.Injective slot) (before after : List (List Bool))
    (value : Fin (k+1)) (r : RegisterFile K) (S : Nat)
    (hsize : ∀ i,(r i).length ≤ S)
    (array : r (slot 0)=encodeWords (before++unary value.val::after))
    (index : r (slot 1)=unary before.length) :
    (program k slot).eval (30*(S+1)+value.val+3) ⟨(program k slot).start,r⟩=
      some ⟨.second (.done value),registers slot after value.val r⟩ := by
  have hget := WordArrayGet.eval_get_linear slot hi before after (unary value.val)
    r S hsize array index
  have hword : WordArrayGet.outputRegisters slot after (unary value.val) r (slot 4)=unary value.val := by
    rw [WordArrayGet.output_value slot hi]
    simp [unary]
  have hdecode := TreeWordFiniteDecode.eval_decode k (slot 4) value
    (WordArrayGet.outputRegisters slot after (unary value.val) r) hword
  have h := sequence_eval (WordArrayGet.program slot) (TreeWordFiniteDecode.program k (slot 4))
    _ _ _ _ _ hget hdecode
  convert h using 1 <;> congr 1

theorem eval_classify_poly (k : Nat) (slot : Fin 6 → Fin (K+1))
    (hi : Function.Injective slot) (before after : List (List Bool))
    (value : Fin (k+1)) (r : RegisterFile K) (S : Nat)
    (hsize : ∀ i,(r i).length ≤ S)
    (array : r (slot 0)=encodeWords (before++unary value.val::after))
    (index : r (slot 1)=unary before.length) :
    (program k slot).eval ((k+33)*(S+1)) ⟨(program k slot).start,r⟩=
      some ⟨.second (.done value),registers slot after value.val r⟩ := by
  have h := eval_classify k slot hi before after value r S hsize array index
  have bound : 30*(S+1)+value.val+3 ≤ (k+33)*(S+1) := by
    have hv := value.isLt
    nlinarith
  have hp := (program k slot).eval_add_fuel _
    ((k+33)*(S+1)-(30*(S+1)+value.val+3)) _ _ h
  simpa only [Nat.add_sub_of_le bound] using hp

theorem registers_frame (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (value : Nat) (r : RegisterFile K)
    (j : Fin (K+1)) (h2 : j≠slot 2) (h3 : j≠slot 3)
    (h4 : j≠slot 4) (h5 : j≠slot 5) :
    registers slot after value r j=r j := by
  rw [registers,Function.update_of_ne h4]
  exact WordArrayGet.output_frame slot hi after (unary value) r j h2 h3 h4 h5

theorem registers_work (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (value : Nat) (r : RegisterFile K) :
    registers slot after value r (slot 2)=encodeWords after ∧
    registers slot after value r (slot 3)=[] ∧
    registers slot after value r (slot 4)=[] ∧
    registers slot after value r (slot 5)=[] := by
  have h2 := (WordArrayGet.readSlots_injective slot hi).extend_apply
    (![encodeWords after,[],(unary value).reverse] : RegisterFile 2)
    (WordArrayGet.frame slot r) 0
  have h3 := (WordArrayGet.readSlots_injective slot hi).extend_apply
    (![encodeWords after,[],(unary value).reverse] : RegisterFile 2)
    (WordArrayGet.frame slot r) 1
  have hout : ¬∃ i,WordArrayGet.readSlots slot i=slot 5 := by
    rintro ⟨i,he⟩
    have he' : (![2,3,4] i : Fin 6)=5 := hi he
    fin_cases i <;> norm_num at he'
  refine ⟨?_,?_,by simp only [registers,Function.update_self],?_⟩
  · rw [registers,Function.update_of_ne (hi.ne (show (2 : Fin 6)≠4 by decide))]
    simpa [WordArrayGet.outputRegisters,WordArrayGet.readSlots] using h2
  · rw [registers,Function.update_of_ne (hi.ne (show (3 : Fin 6)≠4 by decide))]
    simpa [WordArrayGet.outputRegisters,WordArrayGet.readSlots] using h3
  · rw [registers,Function.update_of_ne (hi.ne (show (5 : Fin 6)≠4 by decide)),WordArrayGet.outputRegisters,
      Function.extend_apply' _ _ _ hout]
    simp [WordArrayGet.frame,copyRegisters,WordArrayGet.arraySlots,WordArrayGet.indexSlots,
      Function.update,hi.eq_iff]

theorem registers_bound (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (value : Nat) (r : RegisterFile K) (S : Nat)
    (hsize : ∀ i,(r i).length ≤ S)
    (array : r (slot 0)=encodeWords (before++unary value::after)) :
    ∀ i,(registers slot after value r i).length ≤ S := by
  have ha : (encodeWords after).length ≤ S := by
    have hs := hsize (slot 0)
    rw [array] at hs
    simp only [encodeWords_append,encodeWords_cons,List.length_append] at hs
    omega
  obtain ⟨h2,h3,h4,h5⟩ := registers_work slot hi after value r
  intro i
  by_cases hi2 : i=slot 2
  · simpa only [hi2,h2] using ha
  by_cases hi3 : i=slot 3
  · simp only [hi3,h3,List.length_nil]; omega
  by_cases hi4 : i=slot 4
  · simp only [hi4,h4,List.length_nil]; omega
  by_cases hi5 : i=slot 5
  · simp only [hi5,h5,List.length_nil]; omega
  rw [registers_frame slot hi after value r i hi2 hi3 hi4 hi5]
  exact hsize i

end QuartetApprox.TreeWordClassify
