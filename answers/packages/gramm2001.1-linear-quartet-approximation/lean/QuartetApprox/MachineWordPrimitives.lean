module
public import QuartetApprox.MachineWordSequence
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

/-- Repeated concrete pops clear one register and preserve all others. -/
theorem clear_eval (P : WordProgram K Q) (q exit : Q) (i : Fin (K+1))
    (hc : P.code q=.pop i exit q q) (word : List Bool) (r : RegisterFile K)
    (hr : r i=word) (fuel : Nat) :
    P.eval (word.length+1+fuel) ⟨q,r⟩=
      P.eval fuel ⟨exit,Function.update r i []⟩ := by
  induction word generalizing r with
  | nil =>
    have he : Function.update r i []=r := by simpa only [hr] using Function.update_eq_self i r
    simp only [List.length_nil]
    rw [show (0:Nat)+1+fuel=fuel+1 by omega]
    simp only [eval,step,hc,hr,he]
  | cons b bs ih =>
    have ht : (b::bs).length+1+fuel=(bs.length+1+fuel)+1 := by simp; omega
    rw [ht]
    simp only [eval,step,hc,hr,ite_self]
    rw [ih (Function.update r i bs) (Function.update_self i bs r)]
    simp only [Function.update_idem]

/-- A pop-and-push loop reverses a bit word into another register with an
exact linear clock. Full register-file equality supplies the frame proof. -/
theorem reverse_eval (P : WordProgram K Q) (q exit emitFalse emitTrue : Q)
    (i j : Fin (K+1)) (hij : i≠j)
    (hc : P.code q=.pop i exit emitFalse emitTrue)
    (hf : P.code emitFalse=.push j false q) (ht : P.code emitTrue=.push j true q)
    (word : List Bool) (r : RegisterFile K) (hr : r i=word) (fuel : Nat) :
    P.eval (2*word.length+1+fuel) ⟨q,r⟩=
      P.eval fuel ⟨exit,Function.update (Function.update r i []) j (word.reverse++r j)⟩ := by
  induction word generalizing r with
  | nil =>
    have he : Function.update r i []=r := by simpa only [hr] using Function.update_eq_self i r
    simp only [List.length_nil]
    rw [show 2*(0:Nat)+1+fuel=fuel+1 by omega]
    simp only [eval,step,hc,hr,List.reverse_nil,List.nil_append,he,Function.update_eq_self]
  | cons b bs ih =>
    let r' := Function.update (Function.update r i bs) j (b::r j)
    have hri : r' i=bs := by dsimp [r']; simp [hij]
    have hc' : P.code (if b then emitTrue else emitFalse)=.push j b q := by
      cases b <;> assumption
    have htime : 2*(b::bs).length+1+fuel=((2*bs.length+1+fuel)+1)+1 := by simp; omega
    rw [htime]
    simp only [eval,step,hc,hr,hc',Function.update_of_ne (Ne.symm hij)]
    change P.eval (2*bs.length+1+fuel) ⟨q,r'⟩=_
    rw [ih r' hri]
    have he : Function.update (Function.update r' i []) j (bs.reverse++r' j)=
        Function.update (Function.update r i []) j ((b::bs).reverse++r j) := by
      funext k
      by_cases hki : k=i
      · subst k
        simp [r',Function.update,hij,Ne.symm hij]
      · by_cases hkj : k=j
        · subst k
          simp [r',Function.update,hij,Ne.symm hij,List.reverse_cons,List.append_assoc]
        · simp [r',Function.update,hki,hkj]
    rw [he]

end QuartetApprox.WordProgram
