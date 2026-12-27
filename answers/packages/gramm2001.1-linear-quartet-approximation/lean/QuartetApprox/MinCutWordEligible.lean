module
public import QuartetApprox.MinCutWordAdd
public import QuartetApprox.MachineWordGuard
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram
variable {K : Nat}

def capSlots (slot : Fin 7 → Fin (K+1)) : Fin 3 → Fin (K+1) := fun i => slot (![1,3,6] i)
def limitSlots (slot : Fin 7 → Fin (K+1)) : Fin 3 → Fin (K+1) := fun i => slot (![2,4,6] i)
def sumSlots (slot : Fin 7 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![3,4] i)
def compareSlots (slot : Fin 7 → Fin (K+1)) : Fin 5 → Fin (K+1) := fun i => slot (![0,4,3,5,6] i)

theorem capSlots_injective (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (capSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
theorem limitSlots_injective (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (limitSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
theorem sumSlots_injective (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (sumSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
theorem compareSlots_injective (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (compareSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Compare the saved unary offset flow a=W+f against W+c. All operations
are concrete copies, unary transfer and the proved bit-level comparison. -/
def residualProgram (slot : Fin 7 → Fin (K+1)) :=
  sequence (copyProgram (capSlots slot))
    (sequence (copyProgram (limitSlots slot))
      (sequence (addProgram (sumSlots slot)) (UnaryCompare.preserveProgram (compareSlots slot))))

def summed (slot : Fin 7 → Fin (K+1)) (c W : Nat) (r : RegisterFile K) :=
  addRegisters (sumSlots slot) c W (copyRegisters (limitSlots slot) (copyRegisters (capSlots slot) r))

def residualRegisters (slot : Fin 7 → Fin (K+1)) (a c W : Nat) (r : RegisterFile K) :=
  UnaryCompare.compareRegisters (compareSlots slot) a (W+c) (summed slot c W r)

def residualClock (slot : Fin 7 → Fin (K+1)) (a c W : Nat) (r : RegisterFile K) : Nat :=
  (r (slot 3)).length+(r (slot 4)).length+(r (slot 5)).length+(r (slot 6)).length+
    7*a+16*c+14*W+2*min a (W+c)+50

theorem eval_residual (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (a c W : Nat) (r : RegisterFile K)
    (ha : r (slot 0)=List.replicate a true) (hc : r (slot 1)=List.replicate c true)
    (hW : r (slot 2)=List.replicate W true) :
    (residualProgram slot).eval (residualClock slot a c W r) ⟨(residualProgram slot).start,r⟩=
      some ⟨.second (.second (.second (.second (.second (UnaryCompare.result a (W+c)))))),
        residualRegisters slot a c W r⟩ := by
  let rA := copyRegisters (capSlots slot) r
  let rB := copyRegisters (limitSlots slot) rA
  let rC := summed slot c W r
  have hA := copyProgram_eval (capSlots slot) (capSlots_injective slot hi) r
  have hA' : (copyProgram (capSlots slot)).eval
      ((r (slot 3)).length+(r (slot 6)).length+7*c+10)
      ⟨(copyProgram (capSlots slot)).start,r⟩=some ⟨.second (.second .halt),rA⟩ := by
    simpa [capSlots,hc,rA] using hA
  have hB := copyProgram_eval (limitSlots slot) (limitSlots_injective slot hi) rA
  have hB' : (copyProgram (limitSlots slot)).eval ((r (slot 4)).length+7*W+10)
      ⟨(copyProgram (limitSlots slot)).start,rA⟩=some ⟨.second (.second .halt),rB⟩ := by
    simpa [rA,rB,capSlots,limitSlots,copyRegisters,Function.update,hi.eq_iff,hW] using hB
  have hC := eval_add (sumSlots slot) (sumSlots_injective slot hi) c W rB
    (by simp [rB,rA,capSlots,limitSlots,sumSlots,copyRegisters,Function.update,hi.eq_iff,hc])
    (by simp [rB,limitSlots,sumSlots,copyRegisters,hW,rA,capSlots,Function.update,hi.eq_iff])
  have hD := UnaryCompare.preserveProgram_eval (compareSlots slot) (compareSlots_injective slot hi)
    a (W+c) rC
    (by simp [rC,summed,addRegisters,sumSlots,rB,rA,capSlots,limitSlots,compareSlots,copyRegisters,Function.update,hi.eq_iff,ha])
    (by simp [rC,summed,addRegisters,sumSlots,compareSlots,Nat.add_comm])
  have hD' : (UnaryCompare.preserveProgram (compareSlots slot)).eval
      ((r (slot 5)).length+7*a+7*(W+c)+2*min a (W+c)+25)
      ⟨(UnaryCompare.preserveProgram (compareSlots slot)).start,rC⟩=
      some ⟨.second (.second (UnaryCompare.result a (W+c))),residualRegisters slot a c W r⟩ := by
    simpa [residualRegisters,rC,summed,addRegisters,sumSlots,compareSlots,
      capSlots,limitSlots,copyRegisters,Function.update,hi.eq_iff] using hD
  have hlast := sequence_eval (addProgram (sumSlots slot))
    (UnaryCompare.preserveProgram (compareSlots slot)) _ _ _ _ _ hC hD'
  have hmiddle := sequence_eval (copyProgram (limitSlots slot))
    (sequence (addProgram (sumSlots slot)) (UnaryCompare.preserveProgram (compareSlots slot)))
    _ _ _ _ _ hB' hlast
  have hfirst := sequence_eval (copyProgram (capSlots slot))
    (sequence (copyProgram (limitSlots slot))
      (sequence (addProgram (sumSlots slot)) (UnaryCompare.preserveProgram (compareSlots slot))))
    _ _ _ _ _ hA' hmiddle
  convert hfirst using 1 <;> congr 1 <;> dsimp only [residualClock] <;> omega

theorem residualClock_linear (slot : Fin 7 → Fin (K+1)) (a c W : Nat) (r : RegisterFile K)
    (S : Nat) (size : ∀ i,(r i).length≤S)
    (ha : r (slot 0)=List.replicate a true) (hc : r (slot 1)=List.replicate c true)
    (hW : r (slot 2)=List.replicate W true) : residualClock slot a c W r≤50*(S+1) := by
  have ha' := size (slot 0)
  have hc' := size (slot 1)
  have hW' := size (slot 2)
  rw [ha,List.length_replicate] at ha'
  rw [hc,List.length_replicate] at hc'
  rw [hW,List.length_replicate] at hW'
  have h3 := size (slot 3)
  have h4 := size (slot 4)
  have h5 := size (slot 5)
  have h6 := size (slot 6)
  have hmin := Nat.min_le_left a (W+c)
  unfold residualClock
  omega

theorem residualRegisters_frame (slot : Fin 7 → Fin (K+1)) (a c W : Nat) (r : RegisterFile K)
    (j : Fin (K+1)) (h3 : j≠slot 3) (h4 : j≠slot 4) (h5 : j≠slot 5) (h6 : j≠slot 6) :
    residualRegisters slot a c W r j=r j := by
  simp [residualRegisters,UnaryCompare.compareRegisters,compareSlots,summed,addRegisters,
    sumSlots,copyRegisters,capSlots,limitSlots,Function.update,h3,h4,h5,h6]

theorem comparison_less (a b : Nat) : UnaryCompare.result a b=.less ↔ a<b := by
  unfold UnaryCompare.result
  split_ifs <;> simp_all

/-- The concrete finite comparison state is exactly the residual-edge test used
by the verified flow search. -/
theorem residual_state_correct {α : Type*} [Fintype α] [DecidableEq α]
    (capacities : Flow.Capacity α) (f : Flow.Assignment α) (W : Nat)
    (capacityBound : ∀ x y, capacities x y≤W) (skew : ∀ x y, f x y= -f y x)
    (bound : ∀ x y, f x y≤(capacities x y : Int)) (x y : α) :
    UnaryCompare.result (Flow.encodedFlow W f x y) (W+capacities x y)=.less ↔
      0<Flow.residual capacities f x y := by
  rw [comparison_less]
  exact (Flow.flow_encoding capacities f W capacityBound skew bound x y).2.2

theorem summed_size (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (c W S : Nat) (r : RegisterFile K) (size : ∀ i,(r i).length≤S)
    (hc : r (slot 1)=List.replicate c true) (hW : r (slot 2)=List.replicate W true)
    (hsum : W+c≤S) : ∀ i,(summed slot c W r i).length≤S := by
  have heq : summed slot c W r=
      Function.update (Function.update (Function.update r (slot 3) [])
        (slot 4) (List.replicate (c+W) true)) (slot 6) [] := by
    funext i
    by_cases h3 : i=slot 3
    · subst i
      simp [summed,addRegisters,sumSlots,copyRegisters,capSlots,limitSlots,Function.update,hi.eq_iff]
    by_cases h4 : i=slot 4
    · subst i
      simp [summed,addRegisters,sumSlots,copyRegisters,capSlots,limitSlots,Function.update,hi.eq_iff]
    by_cases h6 : i=slot 6
    · subst i
      simp [summed,addRegisters,sumSlots,copyRegisters,capSlots,limitSlots,Function.update,hi.eq_iff]
    simp [summed,addRegisters,sumSlots,copyRegisters,capSlots,limitSlots,Function.update,h3,h4,h6]
  rw [heq]
  intro i
  by_cases h6 : i=slot 6
  · subst i
    simp
  by_cases h4 : i=slot 4
  · subst i
    simp only [Function.update_of_ne h6,Function.update_self,List.length_replicate]
    omega
  by_cases h3 : i=slot 3
  · subst i
    simp [Function.update,h4,h6]
  simpa [Function.update,h3,h4,h6] using size i

theorem residualRegisters_size (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (a c W S : Nat) (r : RegisterFile K) (size : ∀ i,(r i).length≤S)
    (hc : r (slot 1)=List.replicate c true) (hW : r (slot 2)=List.replicate W true)
    (ha : a≤S) (hsum : W+c≤S) : ∀ i,(residualRegisters slot a c W r i).length≤S := by
  exact compareRegisters_size (compareSlots slot) a (W+c) S (summed slot c W r)
    (summed_size slot hi c W S r size hc hW hsum) ha hsum

end QuartetApprox.MinCut.Word
