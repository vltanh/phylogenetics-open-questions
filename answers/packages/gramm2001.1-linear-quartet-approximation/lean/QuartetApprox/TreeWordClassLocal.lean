module
public import QuartetApprox.TreeWordClassAt
@[expose] public section
namespace QuartetApprox.TreeWordClassify
open WordProgram
open TreeWordRelabel (unary)
variable {K : Nat}

/-- The lookup clock only reads its six actual registers. In particular,
an unrelated output accumulator need not satisfy the working-word bound. -/
theorem lookupClock_local (slot : Fin 6 → Fin (K+1)) (before after : List (List Bool))
    (word : List Bool) (r : RegisterFile K) (S : Nat)
    (hsize : ∀ i,(r (slot i)).length ≤ S)
    (array : r (slot 0)=encodeWords (before++word::after)) :
    WordArrayGet.lookupClock slot before after word r ≤ 30*(S+1) := by
  have harray : (encodeWords (before++word::after)).length ≤ S := by rw [← array]; exact hsize 0
  have hbefore := encodeWords_length_ge before
  have hs2 := hsize 2
  have hs3 := hsize 3
  have hs4 := hsize 4
  have hs5 := hsize 5
  simp only [encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length] at harray
  simp only [WordArrayGet.lookupClock,encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length]
  omega

theorem eval_classify_local (k : Nat) (slot : Fin 6 → Fin (K+1))
    (hi : Function.Injective slot) (before after : List (List Bool))
    (value : Fin (k+1)) (r : RegisterFile K) (S : Nat)
    (hsize : ∀ i,(r (slot i)).length ≤ S)
    (array : r (slot 0)=encodeWords (before++unary value.val::after))
    (index : r (slot 1)=unary before.length) :
    (program k slot).eval ((k+33)*(S+1)) ⟨(program k slot).start,r⟩=
      some ⟨.second (.done value),registers slot after value.val r⟩ := by
  have hget := WordArrayGet.eval_get slot hi before after (unary value.val) r array index
  have hword : WordArrayGet.outputRegisters slot after (unary value.val) r (slot 4)=unary value.val := by
    rw [WordArrayGet.output_value slot hi]
    simp [unary]
  have hdecode := TreeWordFiniteDecode.eval_decode k (slot 4) value
    (WordArrayGet.outputRegisters slot after (unary value.val) r) hword
  have he := sequence_eval (WordArrayGet.program slot) (TreeWordFiniteDecode.program k (slot 4))
    _ _ _ _ _ hget hdecode
  have hclock := lookupClock_local slot before after (unary value.val) r S hsize array
  have bound : WordArrayGet.lookupClock slot before after (unary value.val) r+(value.val+2)+1 ≤ (k+33)*(S+1) := by
    have hv := value.isLt
    nlinarith
  have hp := (program k slot).eval_add_fuel _
    ((k+33)*(S+1)-(WordArrayGet.lookupClock slot before after (unary value.val) r+(value.val+2)+1)) _ _ he
  rw [show (program k slot).start=.first (WordArrayGet.program slot).start from rfl]
  simpa only [Nat.add_sub_of_le bound,program,WordConfig.mapState,registers] using hp

theorem registers_bound_except (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (value : Nat) (r : RegisterFile K) (S : Nat)
    (acc : Fin (K+1)) (h0 : slot 0≠acc)
    (hsize : ∀ i,i≠acc → (r i).length ≤ S)
    (array : r (slot 0)=encodeWords (before++unary value::after)) :
    ∀ i,i≠acc → (registers slot after value r i).length ≤ S := by
  have ha : (encodeWords after).length ≤ S := by
    have hs := hsize (slot 0) h0
    rw [array] at hs
    simp only [encodeWords_append,encodeWords_cons,List.length_append] at hs
    omega
  obtain ⟨h2,h3,h4,h5⟩ := registers_work slot hi after value r
  intro i hiacc
  by_cases hi2 : i=slot 2
  · simpa only [hi2,h2] using ha
  by_cases hi3 : i=slot 3
  · simp only [hi3,h3,List.length_nil]; omega
  by_cases hi4 : i=slot 4
  · simp only [hi4,h4,List.length_nil]; omega
  by_cases hi5 : i=slot 5
  · simp only [hi5,h5,List.length_nil]; omega
  rw [registers_frame slot hi after value r i hi2 hi3 hi4 hi5]
  exact hsize i hiacc

end QuartetApprox.TreeWordClassify

namespace QuartetApprox.TreeWordClassAt
open WordProgram
open TreeWordRelabel (unary)
variable {K : Nat}

theorem eval_at_local (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length)
    (r : RegisterFile K) (S : Nat) (hsize : ∀ i,(r (slot i)).length ≤ S)
    (array : r (slot 0)=encodeWords (words classes)) (index : r (slot 1)=unary x) :
    (TreeWordClassify.program 2 slot).eval (35*(S+1))
      ⟨(TreeWordClassify.program 2 slot).start,r⟩=
      some ⟨.second (.done classes[x]),registers slot classes x hx r⟩ := by
  apply TreeWordClassify.eval_classify_local 2 slot hi (before classes x) (after classes x) classes[x] r S hsize
  · rw [array,split_words classes x hx]
  · rw [before_length classes x hx,index]

theorem registers_bound_except (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length)
    (r : RegisterFile K) (S : Nat) (acc : Fin (K+1)) (h0 : slot 0≠acc)
    (hsize : ∀ i,i≠acc → (r i).length ≤ S)
    (array : r (slot 0)=encodeWords (words classes)) :
    ∀ i,i≠acc → (registers slot classes x hx r i).length ≤ S := by
  apply TreeWordClassify.registers_bound_except slot hi (before classes x) (after classes x) classes[x].val r S acc h0 hsize
  rw [array,split_words classes x hx]

end QuartetApprox.TreeWordClassAt
