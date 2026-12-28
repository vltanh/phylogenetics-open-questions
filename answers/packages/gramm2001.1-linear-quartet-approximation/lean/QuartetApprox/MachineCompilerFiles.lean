module
public import QuartetApprox.MachineCompilerDelete
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def beforeWords (r : RegisterFile K) (i : Fin (K+1)) : List (List Bool) :=
  (List.ofFn r).take i.val

def afterWords (r : RegisterFile K) (i : Fin (K+1)) : List (List Bool) :=
  (List.ofFn r).drop (i.val+1)

@[simp] theorem beforeWords_length (r : RegisterFile K) (i : Fin (K+1)) :
    (beforeWords r i).length=i.val := by
  simp only [beforeWords,List.length_take,List.length_ofFn,Nat.min_eq_left i.isLt.le]

theorem ofFn_decompose (r : RegisterFile K) (i : Fin (K+1)) :
    List.ofFn r=beforeWords r i++r i::afterWords r i := by
  have hi : i.val<(List.ofFn r).length := by simpa only [List.length_ofFn] using i.isLt
  calc
    _ = (List.ofFn r).take i.val++(List.ofFn r).drop i.val := (List.take_append_drop _ _).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hi]; simp only [beforeWords,afterWords,List.getElem_ofFn]

theorem ofFn_update (r : RegisterFile K) (i : Fin (K+1)) (word : List Bool) :
    List.ofFn (Function.update r i word)=(List.ofFn r).set i.val word := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_set]
  · intro j hj hk
    simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn,List.getElem_set]
    by_cases h : i.val=j
    · subst j
      simp only [Fin.eta,Function.update_self,ite_true]
    · have hji : (⟨j,hj⟩ : Fin (K+1))≠i := by
        intro hh
        exact h (congrArg Fin.val hh).symm
      simp only [Function.update_of_ne hji,if_neg h]

theorem ofFn_update_decompose (r : RegisterFile K) (i : Fin (K+1)) (word : List Bool) :
    List.ofFn (Function.update r i word)=beforeWords r i++word::afterWords r i := by
  have hi : i.val<(List.ofFn r).length := by simpa only [List.length_ofFn] using i.isLt
  rw [ofFn_update,List.set_eq_take_append_cons_drop,if_pos hi]
  rfl

/-- Exact tape execution of a push instruction in the functional register
representation, with every representation change proved above. -/
theorem push_file (P : WordProgram K Q) (r : RegisterFile K) (i : Fin (K+1)) (b : Bool) (next : Q)
    (fuel : Nat) :
    P.tapeControl.run (2*(registerFileTape r).length+2+fuel)
      ⟨.normal (.seekPush (beforeRegisters i) i b next),[],
        (registerFileTape r).headD .blank,(registerFileTape r).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.main next),[],
      (registerFileTape (Function.update r i (b::r i))).headD .blank,
      (registerFileTape (Function.update r i (b::r i))).tail⟩ := by
  have hlen : (beforeWords r i++r i::afterWords r i).length=K+1 := by
    rw [← ofFn_decompose,List.length_ofFn]
  have h := push_words P i b next (beforeWords r i) (r i) (afterWords r i)
    (beforeWords_length r i).symm hlen fuel
  simpa only [registerFileTape,ofFn_decompose r i,ofFn_update_decompose r i] using h

def popCost (r : RegisterFile K) (i : Fin (K+1)) (word : List Bool) : Nat :=
  (registerTape (beforeWords r i)).length+3*(registerTape (word::afterWords r i)).length+
    (registerFileTape (Function.update r i word)).length+2

theorem pop_file (P : WordProgram K Q) (r : RegisterFile K) (i : Fin (K+1)) (empty zero one : Q)
    (b : Bool) (word : List Bool) (hr : r i=b::word) (fuel : Nat) :
    P.tapeControl.run (popCost r i word+fuel)
      ⟨.normal (.seekPop (beforeRegisters i) i empty zero one),[],
        (registerFileTape r).headD .blank,(registerFileTape r).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.main (if b then one else zero)),[],
      (registerFileTape (Function.update r i word)).headD .blank,
      (registerFileTape (Function.update r i word)).tail⟩ := by
  have hlen : (beforeWords r i++word::afterWords r i).length=K+1 := by
    rw [← ofFn_update_decompose r i word,List.length_ofFn]
  have h := pop_words P i empty zero one (beforeWords r i) b word (afterWords r i)
    (beforeWords_length r i).symm hlen fuel
  have ht : popCost r i word+fuel=(registerTape (beforeWords r i)).length+
      (3*(registerTape (word::afterWords r i)).length+
        ((registerTape (beforeWords r i++word::afterWords r i)).length+1+fuel)+1) := by
    dsimp only [popCost,registerFileTape]
    rw [ofFn_update_decompose r i word]
    omega
  rw [ht]
  simpa only [registerFileTape,ofFn_decompose r i,ofFn_update_decompose r i,hr] using h

theorem popCost_le (r : RegisterFile K) (i : Fin (K+1)) (b : Bool) (word : List Bool)
    (hr : r i=b::word) : popCost r i word ≤ 4*(registerFileTape r).length+2 := by
  dsimp only [popCost,registerFileTape]
  rw [ofFn_update_decompose r i word,ofFn_decompose r i,hr]
  simp only [registerTape_append,registerTape,List.map_cons,List.cons_append,List.length_append,
    List.length_cons,List.length_map]
  omega

theorem pop_empty_file (P : WordProgram K Q) (r : RegisterFile K) (i : Fin (K+1))
    (empty zero one : Q) (hr : r i=[]) (fuel : Nat) :
    P.tapeControl.run (2*(registerTape (beforeWords r i)).length+2+fuel)
      ⟨.normal (.seekPop (beforeRegisters i) i empty zero one),[],
        (registerFileTape r).headD .blank,(registerFileTape r).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.main empty),[],
      (registerFileTape r).headD .blank,(registerFileTape r).tail⟩ := by
  have hb : (beforeWords r i).length ≤ K+1 := by rw [beforeWords_length]; omega
  have h := pop_empty_words P i empty zero one (beforeWords r i) (afterWords r i)
    (beforeWords_length r i).symm hb fuel
  simpa only [registerFileTape,ofFn_decompose r i,hr] using h

theorem pop_empty_cost_le (r : RegisterFile K) (i : Fin (K+1)) (hr : r i=[]) :
    2*(registerTape (beforeWords r i)).length+2 ≤ 4*(registerFileTape r).length+2 := by
  dsimp only [registerFileTape]
  rw [ofFn_decompose r i,hr]
  simp only [registerTape_append,registerTape,List.map_nil,List.nil_append,List.length_append,List.length_cons]
  omega

/-- Each complete tape file contains at least the separator of register0. -/
theorem registerFileTape_nonempty (r : RegisterFile K) : registerFileTape r≠[] := by
  intro h
  have hh := congrArg List.length h
  rw [registerFileTape_length,List.length_nil] at hh
  omega

theorem bits_word_separator (word : List Bool) (rest : List Symbol) :
    bits (word.map Symbol.bit++Symbol.blank::rest)=word := by
  induction word with
  | nil => rfl
  | cons b bs ih => simpa only [List.map_cons,List.cons_append,bits] using congrArg (b::·) ih

theorem bits_registerFile (r : RegisterFile K) :
    bits ((registerFileTape r).headD .blank::(registerFileTape r).tail)=r 0 := by
  simp only [registerFileTape,List.ofFn_succ,registerTape]
  cases hr : r 0 with
  | nil => simp only [List.map_nil,List.nil_append,List.headD_cons,List.tail_cons,bits]
  | cons b bs =>
    simp only [List.map_cons,List.cons_append,List.headD_cons,List.tail_cons]
    exact bits_word_separator (b::bs) _

end QuartetApprox.WordProgram
