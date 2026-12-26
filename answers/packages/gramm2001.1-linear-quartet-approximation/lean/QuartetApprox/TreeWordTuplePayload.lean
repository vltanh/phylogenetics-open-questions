module
public import QuartetApprox.TreeWordLocalCollectionData
@[expose] public section
namespace QuartetApprox.TreeWordTuplePayload
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 8000
set_option synthInstance.maxSize 30000

def slots {K b : Nat} (source : Fin b → Fin (K+1)) (target : Fin (K+1)) (work : Fin 2 → Fin (K+1))
    (i : Fin b) : Fin 4 → Fin (K+1) := ![source i,target,work 0,work 1]
def body {K b : Nat} (source : Fin b → Fin (K+1)) (target : Fin (K+1)) (work : Fin 2 → Fin (K+1))
    (i : Fin b) := TreeWordEncodeSaved.program.mapRegisters (slots source target work i)
def program {K b : Nat} (source : Fin b → Fin (K+1)) (target : Fin (K+1)) (work : Fin 2 → Fin (K+1)) :=
  chain (body source target work) (List.finRange b).reverse
def writes {K : Nat} (target : Fin (K+1)) (work : Fin 2 → Fin (K+1)) : Finset (Fin (K+1)) :=
  {target,work 0,work 1}
def words {b : Nat} (anchors : Fin b → Nat) (done : List (Fin b)) : List Bool :=
  encodeWords (done.reverse.map (fun i => unary (anchors i)))

theorem words_snoc {b : Nat} (anchors : Fin b → Nat) (done : List (Fin b)) (i : Fin b) :
    words anchors (done++[i])=encodeWord (unary (anchors i))++words anchors done := by
  simp only [words,List.reverse_append,List.reverse_singleton,List.map_append,List.map_cons,List.map_nil,
    encodeWords_append,encodeWords_cons,encodeWords_nil,List.append_nil]

theorem words_length {b : Nat} (anchors : Fin b → Nat) (n : Nat) (bounded : ∀ i,anchors i<n)
    (done : List (Fin b)) : (words anchors done).length ≤ done.length*(2*n+1) := by
  have hh := TreeWordLocalInput.encodeWords_length_bound (done.reverse.map (fun i => unary (anchors i))) n (by
    intro word hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    simp only [unary,List.length_replicate]
    exact Nat.le_of_lt (bounded i))
  simpa only [words,List.length_map,List.length_reverse] using hh

theorem slots_injective {K b : Nat} (source : Fin b → Fin (K+1)) (target : Fin (K+1)) (work : Fin 2 → Fin (K+1))
    (hi : Function.Injective work) (ht : ∀ j,target≠work j)
    (hs : ∀ i,source i≠target ∧ ∀ j,source i≠work j) (i : Fin b) : Function.Injective (slots source target work i) := by
  have h0 := (hs i).1
  have h1 := (hs i).2 0
  have h2 := (hs i).2 1
  have h0' := Ne.symm h0
  have h1' := Ne.symm h1
  have h2' := Ne.symm h2
  have h3 := ht 0
  have h4 := ht 1
  have h3' := Ne.symm h3
  have h4' := Ne.symm h4
  have h5 := hi.ne (show (0 : Fin 2)≠1 by decide)
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [slots]

/-- Serialize a fixed-width tuple of genuine saved unary input labels.
The finite controller contains register addresses, never runtime labels. -/
theorem payload_runs {K b : Nat} (source : Fin b → Fin (K+1)) (target : Fin (K+1)) (work : Fin 2 → Fin (K+1))
    (hi : Function.Injective work) (ht : ∀ j,target≠work j)
    (hs : ∀ i,source i≠target ∧ ∀ j,source i≠work j)
    (anchors : Fin b → Nat) (n S : Nat) (bounded : ∀ i,anchors i<n)
    (r : RegisterFile K) (small : WordBound S r) (saved : ∀ i,r (source i)=unary (anchors i))
    (empty : r target=[]) (space : b*(2*n+1) ≤ S) :
    (program source target work).Runs (b*(20*(S+1)+1)+1) r (fun final =>
      final target=encodeWords ((List.ofFn anchors).map unary) ∧ WordBound S final ∧
      StreamFrame (writes target work) final r) := by
  let whole := (List.finRange b).reverse
  let Code (done : List (Fin b)) (f : RegisterFile K) : Prop :=
    f target=words anchors done ∧ WordBound S f ∧ StreamFrame (writes target work) f r
  have step (done : List (Fin b)) (i : Fin b) (rest : List (Fin b)) (eq : whole=done++i::rest)
      (f : RegisterFile K) (code : Code done f) :
      (body source target work i).Runs (20*(S+1)) f (Code (done++[i])) := by
    have hsrc : f (source i)=unary (anchors i) :=
      (code.2.2 (source i) (by
        simpa only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] using
          And.intro (hs i).1 (And.intro ((hs i).2 0) ((hs i).2 1)))).trans (saved i)
    have hlen : done.length+1≤b := by
      have hh := congrArg List.length eq
      simp only [whole,List.length_reverse,List.length_finRange,List.length_append,List.length_cons] at hh
      omega
    have newSize : (encodeWord (f (source i))++f target).length ≤ S := by
      rw [hsrc,code.1,← words_snoc]
      exact (words_length anchors n bounded (done++[i])).trans (by
        simp only [List.length_append,List.length_singleton]
        exact (Nat.mul_le_mul_right (2*n+1) hlen).trans space)
    have he := TreeWordEncodeSaved.eval_encode_saved (slots source target work i) (slots_injective source target work hi ht hs i) f
    have hr : (body source target work i).Runs
        ((f (work 0)).length+(f (work 1)).length+12*(f (source i)).length+17) f (Code (done++[i])) := by
      refine ⟨_,he,?_,?_,?_⟩
      · change TreeWordEncodeSaved.framedResult (slots source target work i) f target=words anchors (done++[i])
        simp only [TreeWordEncodeSaved.framedResult,slots,Matrix.cons_val,Function.update_self,hsrc,code.1,words_snoc]
      · change WordBound S (Function.update (Function.update (Function.update f (work 0) []) (work 1) []) target
          (encodeWord (f (source i))++f target))
        exact WordBound.update S _ (WordBound.update S _ (WordBound.update S f code.2.1 (work 0) [] (by simp))
          (work 1) [] (by simp)) target _ newSize
      · intro j hj
        have hnot : j≠target ∧ j≠work 0 ∧ j≠work 1 := by
          simpa only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
        change TreeWordEncodeSaved.framedResult (slots source target work i) f j=r j
        simp only [TreeWordEncodeSaved.framedResult,slots,Matrix.cons_val,Function.update_of_ne hnot.1,
          Function.update_of_ne hnot.2.1,Function.update_of_ne hnot.2.2]
        exact code.2.2 j hj
    exact hr.mono (by have h0 := code.2.1 (work 0); have h1 := code.2.1 (work 1); have h2 := code.2.1 (source i); omega)
  have initial : Code [] r := ⟨by simpa [words] using empty,small,by intro _ _; rfl⟩
  have hh := chain_runs_prefix (body source target work) whole Code (20*(S+1)) step r initial
  have hpost := hh.post (next := fun final => final target=words anchors whole ∧ WordBound S final ∧
    StreamFrame (writes target work) final r) (by intro _ hp; exact hp)
  simpa only [program,whole,List.length_reverse,List.length_finRange,words,List.reverse_reverse,
    List.finRange,List.map_ofFn,List.length_ofFn,Function.comp_def] using hpost

theorem program_finite {K b : Nat} (source : Fin b → Fin (K+1)) (target : Fin (K+1)) (work : Fin 2 → Fin (K+1)) :
    Finite (Control (program source target work)) := by infer_instance

end QuartetApprox.TreeWordTuplePayload
